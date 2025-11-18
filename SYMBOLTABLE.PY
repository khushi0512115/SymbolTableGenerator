"""
symbol_table_cpp_lookup.py

Single-file Flask app: paste C++ code -> auto-extract symbols -> lookup by name only.

Run:
    pip install flask
    python symbol_table_cpp_lookup.py

Open http://127.0.0.1:5000
"""

"""
symbol_table_full_web_app.py

Comprehensive single-file Flask application for a Compiler Design PBL.
Features included:
- Lexical analyzer (tokenizes C++-like code: keywords, identifiers, literals, operators, separators)
- Scope-aware symbol table generation (variables & functions) with push/pop based on braces
- Semantic checks: duplicate declaration in same scope, usage of undeclared identifiers (simple line-by-line heuristic)
- Lookup-only UI: paste code -> Analyze -> Lookup name (shows details or INVALID IDENTIFIER)
- Tokens view, Symbol Table view (per-scope), Semantic errors view
- Export symbol table as JSON / CSV

Run:
    pip install flask
    python symbol_table_full_web_app.py

Open http://127.0.0.1:5000

Notes / limitations:
- This is a heuristic C++ analyzer for student projects. It handles common cases (primitive types, std::string, pointers, arrays, simple function signatures) but isn't a full C++ parser (templates, macros, complex declarators may not be parsed correctly).
- Semantic checks are basic and intended for PBL demonstration: they catch obvious undeclared uses and same-scope redeclarations.

"""

from flask import Flask, request, render_template_string, jsonify, send_file
from dataclasses import dataclass, asdict, field
from collections import OrderedDict
from typing import Optional, Dict, List, Tuple
import itertools, re, io, json, csv

app = Flask(__name__)
_counter = itertools.count(1000)

# approximate sizes
SIZE_MAP = {
    'char': 1, 'bool': 1, 'short': 2, 'int': 4, 'long': 8,
    'float': 4, 'double': 8, 'long long': 8, 'std::string': 24, 'string': 24
}

KEYWORDS = set(["int","float","double","char","bool","long","short","if","else","for","while","return","void","auto","struct","class","break","continue","switch","case","default","const","static"])

@dataclass
class Symbol:
    name: str
    kind: str = 'variable'    # variable / function / param
    data_type: str = 'int'
    scope_level: int = 0
    size: int = 0
    address: int = field(default_factory=lambda: next(_counter))
    declared_line: Optional[int] = None
    extra: Dict = field(default_factory=dict)

    def to_dict(self):
        return asdict(self)

class SymbolTable:
    def __init__(self):
        self.scopes: List[OrderedDict] = [OrderedDict()]
        self.current_scope_level = 0

    def clear(self):
        self.scopes = [OrderedDict()]
        self.current_scope_level = 0

    def push_scope(self):
        self.scopes.append(OrderedDict())
        self.current_scope_level += 1

    def pop_scope(self):
        if self.current_scope_level == 0:
            raise RuntimeError('Cannot pop global')
        self.scopes.pop()
        self.current_scope_level -= 1

    def insert_symbol(self, sym: Symbol) -> Tuple[bool,str]:
        scope = self.scopes[self.current_scope_level]
        if sym.name in scope:
            return False, f"Redeclaration of '{sym.name}' in same scope {self.current_scope_level}"
        sym.scope_level = self.current_scope_level
        scope[sym.name] = sym
        return True, 'ok'

    def lookup(self, name: str) -> Optional[Symbol]:
        for lvl in range(self.current_scope_level, -1, -1):
            scope = self.scopes[lvl]
            if name in scope:
                return scope[name]
        return None

    def list_current(self):
        return [s.to_dict() for s in self.scopes[self.current_scope_level].values()]

    def list_all(self):
        all_syms = []
        for lvl, scope in enumerate(self.scopes):
            for s in scope.values():
                all_syms.append(s.to_dict())
        return all_syms

    def to_json_bytes(self):
        data = {'scopes': [{k:v.to_dict() for k,v in scope.items()} for scope in self.scopes]}
        return json.dumps(data, indent=2).encode('utf-8')

    def to_csv_bytes(self):
        rows=[]
        for lvl, scope in enumerate(self.scopes):
            for s in scope.values():
                d=s.to_dict(); d['scope_level']=lvl; rows.append(d)
        headers=['name','kind','data_type','scope_level','size','address','declared_line']
        buf=io.StringIO(); writer=csv.DictWriter(buf, fieldnames=headers); writer.writeheader()
        for r in rows: writer.writerow({k:r.get(k,'') for k in headers})
        return buf.getvalue().encode('utf-8')

st = SymbolTable()

# ---------- Lexer patterns ----------
token_specification = [
    ('COMMENT',   r'//.*|/\*[^*]*\*+(?:[^/*][^*]*\*+)*/'),
    ('STRING',    r'"(\\.|[^"\\])*"'),
    ('CHAR',      r"\'(?:\\.|[^'\\])\'"),
    ('NUMBER',    r'\b\d+(?:\.\d+)?\b'),
    ('ID',        r'\b[A-Za-z_]\w*\b'),
    ('OP',        r'==|!=|<=|>=|->|\+\+|--|&&|\|\||[+\-*/%=&|<>!~^]'),
    ('SEMI',      r';'),
    ('COMMA',     r','),
    ('LPAREN',    r'\('),
    ('RPAREN',    r'\)'),
    ('LBRACE',    r'\{'),
    ('RBRACE',    r'\}'),
    ('LBRACK',    r'\['),
    ('RBRACK',    r'\]'),
    ('SKIP',      r'[ \t]+'),
    ('NEWLINE',   r'\n'),
    ('MISMATCH',  r'.')
]
master_pat = re.compile('|'.join('(?P<%s>%s)' % pair for pair in token_specification), re.S)

# ---------- Helper functions ----------

def infer_size(ctype: str) -> int:
    c = re.sub(r'\s+',' ', ctype.strip())
    if c in SIZE_MAP: return SIZE_MAP[c]
    for k in SIZE_MAP:
        if k in c: return SIZE_MAP[k]
    return 0

def tokenize(code: str) -> List[Dict]:
    tokens=[]
    line_num=1
    for mo in master_pat.finditer(code):
        kind = mo.lastgroup
        value = mo.group()
        if kind == 'NEWLINE':
            line_num += 1
            continue
        if kind == 'SKIP' or kind == 'COMMENT':
            continue
        if kind == 'ID':
            if value in KEYWORDS:
                kind = 'KEYWORD'
        tokens.append({'type':kind,'value':value,'line':line_num})
    return tokens

# ---------- Analyzer: builds symbol table with scope tracking & semantic checks ----------

def analyze_code(code: str) -> Dict:
    st.clear()
    errors = []
    tokens = tokenize(code)

    # simple state: process tokens sequentially; maintain scope stack with level count
    scope_stack = [0]  # just track levels
    i = 0
    n = len(tokens)
    while i < n:
        tok = tokens[i]
        # scope open/close
        if tok['type'] == 'LBRACE':
            st.push_scope(); i+=1; continue
        if tok['type'] == 'RBRACE':
            try: st.pop_scope()
            except Exception as e: errors.append({'line':tok['line'],'msg':str(e)})
            i+=1; continue
        # function detection: KEYWORD (type) ID LPAREN ... RPAREN {  OR ending with ;
        if tok['type'] == 'KEYWORD' and tok['value'] in ('int','void','float','double','char','bool','long','short','string','std::string'):
            # lookahead for ID
            if i+1 < n and tokens[i+1]['type']=='ID':
                dtype = tok['value']
                name_tok = tokens[i+1]
                # function? check next non-skip token
                j = i+2
                if j < n and tokens[j]['type']=='LPAREN':
                    # find matching RPAREN
                    depth=1; j+=1
                    while j<n and depth>0:
                        if tokens[j]['type']=='LPAREN': depth+=1
                        elif tokens[j]['type']=='RPAREN': depth-=1
                        j+=1
                    params_tokens = tokens[i+3:j-1] if j-1>i+2 else []
                    # treat as function declaration/definition
                    sym = Symbol(name=name_tok['value'], kind='function', data_type=dtype, size=0, declared_line=name_tok['line'])
                    # collect param names and types (very heuristic)
                    params=[]
                    k=0
                    while k < len(params_tokens):
                        t=params_tokens[k]
                        if t['type']=='KEYWORD':
                            ptype=t['value']
                            if k+1 < len(params_tokens) and params_tokens[k+1]['type']=='ID':
                                pname=params_tokens[k+1]['value']
                                params.append({'type':ptype,'name':pname})
                                # insert parameter as symbol in function scope later? we'll store as extra
                                k+=2; continue
                        k+=1
                    sym.extra['params']=params
                    ok,msg = st.insert_symbol(sym)
                    if not ok: errors.append({'line':sym.declared_line,'msg':msg})
                    i = j; continue
                else:
                    # variable declarations fall through to other logic
                    pass
        # variable declaration detection: KEYWORD followed by one or more declarators ending with SEMI
        if tok['type']=='KEYWORD' and tok['value'] in ('int','float','double','char','bool','long','short','string','std::string'):
            dtype = tok['value']
            j=i+1
            declarators=[]
            while j < n and tokens[j]['type'] != 'SEMI':
                declarators.append(tokens[j]); j+=1
            # parse declarators separated by COMMA
            cur=[]
            for d in declarators:
                if d['type']=='COMMA':
                    if cur:
                        name = extract_name_from_declarator(cur)
                        if name:
                            sym = Symbol(name=name, kind='variable', data_type=dtype, size=(8 if '*' in ''.join(t['value'] for t in cur) else infer_size(dtype)), declared_line=d['line'])
                            ok,msg = st.insert_symbol(sym)
                            if not ok: errors.append({'line':sym.declared_line,'msg':msg})
                        cur=[]
                else:
                    cur.append(d)
            if cur:
                name = extract_name_from_declarator(cur)
                if name:
                    sym = Symbol(name=name, kind='variable', data_type=dtype, size=(8 if '*' in ''.join(t['value'] for t in cur) else infer_size(dtype)), declared_line=cur[0]['line'])
                    ok,msg = st.insert_symbol(sym)
                    if not ok: errors.append({'line':sym.declared_line,'msg':msg})
            i = j+1 if j<n and tokens[j]['type']=='SEMI' else j
            continue
        # usage check: identifier used (ID) — if not declared anywhere, flag undeclared
        if tok['type']=='ID':
            name = tok['value']
            if name not in KEYWORDS:
                found = st.lookup(name)
                if not found:
                    errors.append({'line':tok['line'],'msg':f"Undeclared identifier '{name}'"})
        i+=1
    return {'tokens':tokens,'symbols':st.to_json_bytes().decode('utf-8'),'errors':errors}

# helper to extract a name from declarator token list

def extract_name_from_declarator(tokens_list: List[Dict]) -> Optional[str]:
    # tokens_list is small sequence like ['*','p'] or ['p'] or ['p','=','10']
    for t in tokens_list:
        if t['type']=='ID':
            return t['value']
    return None

# ---------- Routes & UI ----------
@app.route('/')
def index():
    return render_template_string(HTML_PAGE)

@app.route('/analyze', methods=['POST'])
def analyze():
    code = request.form.get('code','')
    if not code.strip():
        return jsonify({'ok':False,'error':'No code provided'}),400
    res = analyze_code(code)
    return jsonify({'ok':True,'tokens':res['tokens'],'errors':res['errors'],'symbols':json.loads(res['symbols'])})

@app.route('/lookup')
def lookup():
    name = request.args.get('name','').strip()
    if not name:
        return jsonify({'ok':False,'error':'Name required'}),400
    sym = st.lookup(name)
    if not sym:
        return jsonify({'ok':False,'error':'INVALID IDENTIFIER'},),404
    return jsonify({'ok':True,'symbol':sym.to_dict()})

@app.route('/export/json')
def export_json():
    return send_file(io.BytesIO(st.to_json_bytes()), download_name='symbols.json', as_attachment=True, mimetype='application/json')

@app.route('/export/csv')
def export_csv():
    return send_file(io.BytesIO(st.to_csv_bytes()), download_name='symbols.csv', as_attachment=True, mimetype='text/csv')

# ---------- HTML UI ----------
HTML_PAGE = r"""
<!doctype html>
<html>
<head>
  <meta charset="utf-8">
  <meta name="viewport" content="width=device-width,initial-scale=1">
  <title>Compiler PBL — Lexer & Symbol Table</title>
  <link href="https://cdn.jsdelivr.net/npm/bootstrap@5.3.0/dist/css/bootstrap.min.css" rel="stylesheet">
  <style>.mono{font-family:monospace; font-size:0.9rem;} pre.small{font-size:0.85rem}</style>
</head>
<body class="bg-light">
<div class="container py-4">
  <h3>Lexical Analyzer & Symbol Table Generator</h3>
  <p class="text-muted">Paste C++ code below, click <strong>Analyze</strong>. Symbol table is scope-aware. Lookup any identifier to show details or INVALID.</p>

  <div class="mb-3">
    <textarea id="code" class="form-control" rows="12" placeholder="int x=10; float y; int add(int a,int b){ return a+b; }\n"></textarea>
  </div>
  <div class="mb-2">
    <button id="analyze" class="btn btn-primary">Analyze</button>
    <a id="exp-json" href="/export/json" class="btn btn-outline-secondary ms-2">Export Symbols JSON</a>
    <a id="exp-csv" href="/export/csv" class="btn btn-outline-secondary ms-1">Export CSV</a>
    <span id="count" class="ms-3 text-success"></span>
  </div>

  <div class="row">
    <div class="col-md-6">
      <div class="card mb-3">
        <div class="card-body">
          <h6>Tokens</h6>
          <pre id="tokens" class="small mono"></pre>
        </div>
      </div>

      <div class="card mb-3">
        <div class="card-body">
          <h6>Semantic Errors</h6>
          <pre id="errors" class="text-danger small"></pre>
        </div>
      </div>
    </div>

    <div class="col-md-6">
      <div class="card mb-3">
        <div class="card-body">
          <label class="form-label">Lookup identifier</label>
          <div class="input-group mb-2">
            <input id="name" class="form-control" placeholder="Enter name e.g. x">
            <button id="lookup" class="btn btn-outline-primary">Lookup</button>
          </div>
          <div id="result"></div>
        </div>
      </div>

      <div class="card">
        <div class="card-body">
          <h6>Symbol Table (all scopes)</h6>
          <pre id="symbols" class="small mono"></pre>
        </div>
      </div>
    </div>
  </div>

</div>
<script>
async function postForm(path, data){ const f = new FormData(); f.append('code', data); const r = await fetch(path,{method:'POST', body: f}); return r.json(); }

function renderTokens(tokens){ const out = tokens.map(t=>`[${t.line}] ${t.type}: ${t.value}`).join('\n'); document.getElementById('tokens').textContent = out; }
function renderErrors(errs){ if(!errs || errs.length==0) document.getElementById('errors').textContent='(none)'; else document.getElementById('errors').textContent = errs.map(e=>`[line ${e.line}] ${e.msg}`).join('\n'); }
function renderSymbols(j){ if(!j || !j.scopes) { document.getElementById('symbols').textContent='(none)'; return;} let out=''; j.scopes.forEach((sc,idx)=>{ out+=`-- scope ${idx} --\n`; for(let k in sc) out+=k+' => '+JSON.stringify(sc[k])+"\n"; }); document.getElementById('symbols').textContent = out; }

async function analyze(){ const code = document.getElementById('code').value; if(!code.trim()){ alert('Paste code'); return;} const res = await postForm('/analyze', code); if(res.ok){ document.getElementById('count').textContent = Object.keys(res.symbols.scopes.reduce((a,s)=>Object.assign(a,s),{})).length + ' symbols'; renderTokens(res.tokens); renderErrors(res.errors); renderSymbols(res.symbols); } else { alert('Error: '+(res.error||'')); } }

async function lookup(){ const name = document.getElementById('name').value.trim(); if(!name){ alert('enter name'); return;} const r = await fetch('/lookup?name='+encodeURIComponent(name)); if(r.status==200){ const j=await r.json(); document.getElementById('result').innerHTML = '<div class="alert alert-success"><pre>'+JSON.stringify(j.symbol,null,2)+'</pre></div>'; } else if(r.status==404){ document.getElementById('result').innerHTML = '<div class="alert alert-danger"><strong>INVALID IDENTIFIER</strong></div>'; } else { const j=await r.json(); alert('Error: '+(j.error||r.status)); } }

document.getElementById('analyze').addEventListener('click', analyze);
document.getElementById('lookup').addEventListener('click', lookup);
document.getElementById('name').addEventListener('keyup', function(e){ if(e.key==='Enter') lookup(); });

</script>
</body>
</html>
"""

if __name__ == '__main__':
    app.run(debug=True)
