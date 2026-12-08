const $=s=>document.querySelector(s),sum=a=>a.reduce((x,y)=>x+y,0),cp=X=>X.map(r=>r.slice());
const DEF=()=>({src:['Warehouse A','Warehouse B','Warehouse C'],dst:['Deira','Marina','JLT','Sharjah'],
 C:[[8,6,10,9],[9,12,13,7],[14,9,16,5]],S:[120,80,100],D:[70,60,90,80]});
let P=DEF(),F=[],fi=0,timer=null,R,METH='nwc';const initM=()=>METH=='modi'?$('#mstart').value:METH;
/* ---------- algorithms ---------- */
function balance(p){const C=p.C.map(r=>r.slice()),S=p.S.slice(),D=p.D.slice(),src=p.src.slice(),dst=p.dst.slice();
 const a=sum(S),b=sum(D);if(a>b){D.push(a-b);dst.push('Dummy customer');C.forEach(r=>r.push(0))}
 else if(b>a){S.push(b-a);src.push('Dummy warehouse');C.push(D.map(()=>0))}return{C,S,D,src,dst,m:S.length,n:D.length}}
const cost=(q,X)=>{let t=0;X.forEach((r,i)=>r.forEach((x,j)=>{if(x!=null)t+=x*q.C[i][j]}));return t};
function fix(X,m,n){const p=[...Array(m+n).keys()],f=x=>p[x]==x?x:(p[x]=f(p[x]));let c=0;
 for(let i=0;i<m;i++)for(let j=0;j<n;j++)if(X[i][j]!=null){p[f(i)]=f(m+j);c++}
 for(let i=0;i<m;i++)for(let j=0;j<n;j++)if(c<m+n-1&&X[i][j]==null&&f(i)!=f(m+j)){X[i][j]=0;p[f(i)]=f(m+j);c++}}
// ===== PHASE 1: initial feasible solutions. Every step stores a snapshot so the UI can replay it =====
function initial(q,meth){const{m,n,C}=q,s=q.S.slice(),d=q.D.slice(),X=C.map(r=>r.map(()=>null)),st=[];let pen=null;
 const put=(i,j,why)=>{const sb=s[i],db=d[j],k=Math.min(sb,db);X[i][j]=k;s[i]-=k;d[j]-=k;
  let res=s[i]==0&&d[j]==0?'Row <b>and</b> column are both used up (degenerate): cross out one, and the next cell gets a 0 allocation to keep m+n−1 basic cells.'
   :s[i]==0?`Supply of ${q.src[i]} is used up → cross out its row.`:`Demand of ${q.dst[j]} is met → cross out its column.`;
  st.push({i,j,k,s:s.slice(),d:d.slice(),X:cp(X),pen,why:`${why}<br>Allocate min(supply ${sb}, demand ${db}) = <b>${k}</b> units on ${q.src[i]} → ${q.dst[j]}.<br>${res}`})};
 if(meth=='nwc'){let i=0,j=0;while(i<m&&j<n){put(i,j,`North-west corner = top-left cell not crossed out: (${q.src[i]}, ${q.dst[j]}). Costs are ignored.`);
   if(s[i]<=d[j]&&!(s[i]==0&&d[j]==0&&j==n-1))i++;else j++}}
 else if(meth=='lcm'){const cells=[];C.forEach((r,i)=>r.forEach((c,j)=>cells.push([c,i,j])));cells.sort((a,b)=>a[0]-b[0]);
  for(const[c,i,j]of cells)if(s[i]>0&&d[j]>0)put(i,j,`Smallest cost among cells not crossed out is <b>${c}</b> at (${q.src[i]}, ${q.dst[j]}).`)}
 else{while(sum(s)>0){const ra=[...Array(m).keys()].filter(i=>s[i]>0),ca=[...Array(n).keys()].filter(j=>d[j]>0);
  const pf=a=>{a=a.slice().sort((x,y)=>x-y);return a.length>1?a[1]-a[0]:a[0]};
  const rp=Array(m).fill(null),cpn=Array(n).fill(null);ra.forEach(i=>rp[i]=pf(ca.map(j=>C[i][j])));ca.forEach(j=>cpn[j]=pf(ra.map(i=>C[i][j])));
  let b={t:'r',x:ra[0],p:rp[ra[0]]};ra.forEach(i=>{if(rp[i]>b.p)b={t:'r',x:i,p:rp[i]}});ca.forEach(j=>{if(cpn[j]>b.p)b={t:'c',x:j,p:cpn[j]}});
  let i,j;if(b.t=='r'){i=b.x;j=ca.reduce((a,c)=>C[i][c]<C[i][a]?c:a)}else{j=b.x;i=ra.reduce((a,c)=>C[c][j]<C[a][j]?c:a)}
  pen={rp,cp:cpn,type:b.t,idx:b.x};
  put(i,j,`Penalty = (2nd smallest cost − smallest cost) of each active row/column (computed before this allocation). Largest penalty = <b>${b.p}</b> on ${b.t=='r'?q.src[b.x]:q.dst[b.x]}. Pick the cheapest cell in that line: cost ${C[i][j]}.`)}}
 const before=cp(X);fix(X,m,n);const zeros=[];X.forEach((r,i)=>r.forEach((x,j)=>{if(x!=null&&before[i][j]==null)zeros.push(`${q.src[i]}→${q.dst[j]}`)}));
 return{X,st,zeros}}
function loop(X,m,n,ei,ej){const set=new Set();X.forEach((r,i)=>r.forEach((x,j)=>{if(x!=null)set.add(i*n+j)}));set.add(ei*n+ej);
 let ch=true;while(ch){ch=false;for(let i=0;i<m;i++){const r=[...set].filter(k=>Math.floor(k/n)==i);if(r.length==1){set.delete(r[0]);ch=true}}
  for(let j=0;j<n;j++){const c=[...set].filter(k=>k%n==j);if(c.length==1){set.delete(c[0]);ch=true}}}
 const path=[[ei,ej]];let cur=ei*n+ej,h=true;do{const nx=[...set].find(k=>k!=cur&&(h?Math.floor(k/n)==Math.floor(cur/n):k%n==cur%n));path.push([Math.floor(nx/n),nx%n]);cur=nx;h=!h}while(cur!=ei*n+ej);path.pop();return path}
// ===== PHASE 2: MODI (u-v) method. Each iteration records everything needed to replay the 4 textbook steps =====
function modi(q,X0){const{m,n,C}=q;let X=cp(X0);const its=[];
 for(let it=0;it<200;it++){const u=Array(m).fill(null),v=Array(n).fill(null),eqs=[];u[0]=0;eqs.push('Set u<sub>1</sub> = 0');let ch=true;
  while(ch){ch=false;for(let i=0;i<m;i++)for(let j=0;j<n;j++)if(X[i][j]!=null){
   if(u[i]!=null&&v[j]==null){v[j]=C[i][j]-u[i];eqs.push(`v<sub>${j+1}</sub> = c<sub>${i+1}${j+1}</sub> − u<sub>${i+1}</sub> = ${C[i][j]} − ${u[i]} = <b>${v[j]}</b>`);ch=true}
   else if(v[j]!=null&&u[i]==null){u[i]=C[i][j]-v[j];eqs.push(`u<sub>${i+1}</sub> = c<sub>${i+1}${j+1}</sub> − v<sub>${j+1}</sub> = ${C[i][j]} − ${v[j]} = <b>${u[i]}</b>`);ch=true}}}
  const d=C.map((r,i)=>r.map((c,j)=>X[i][j]==null?c-u[i]-v[j]:null));let mn=-1e-9,e=null;
  d.forEach((r,i)=>r.forEach((x,j)=>{if(x!=null&&x<mn){mn=x;e=[i,j]}}));
  const rec={u,v,d,eqs,X:cp(X),cost:cost(q,X),e};its.push(rec);if(!e)break;
  const L=loop(X,m,n,e[0],e[1]);rec.L=L;const th=Math.min(...L.filter((_,k)=>k%2).map(([i,j])=>X[i][j]));rec.th=th;
  X[e[0]][e[1]]=0;let lv=null;L.forEach(([i,j],k)=>{X[i][j]+=k%2?-th:th;if(k%2&&X[i][j]==0&&!lv)lv=[i,j]});X[lv[0]][lv[1]]=null;rec.lv=lv}
 return its}
function solve(p,meth){const q=balance(p),ini=initial(q,meth),its=modi(q,ini.X),Xf=its[its.length-1].X;
 return{q,ini,its,Xf,c0:cost(q,ini.X),cf:cost(q,Xf)}}
/* ---------- rendering helpers ---------- */
function tbl(q,X,f={}){const rem=f.rem,pen=f.pen,rx=i=>rem&&rem.s[i]==0,cx=j=>rem&&rem.d[j]==0,nc=q.n+2+(pen?1:0)+(f.u?1:0);
 let h=`<table><tr><th></th>${q.dst.map((t,j)=>`<th class="${cx(j)?'x':''}">${t}<br><small>demand ${q.D[j]}${rem?` · left ${rem.d[j]}`:''}</small></th>`).join('')}<th>Supply${rem?' · left':''}</th>${pen?'<th>Row penalty</th>':''}${f.u?'<th>u</th>':''}</tr>`;
 q.C.forEach((r,i)=>{h+=`<tr><th class="${rx(i)?'x':''}">${q.src[i]}</th>`;r.forEach((c,j)=>{let cl='c',sg='',x=X[i][j];if(x!=null)cl+=' basic';
  const k=f.L?f.L.findIndex(a=>a[0]==i&&a[1]==j):-1;
  if(k>=0){cl+=k==0?' enter':k%2?' minus':' plus';sg=`<span class=sg style="color:${k%2?'var(--mi)':'var(--pl)'}">${k%2?'−':'+'}</span>`}
  if(f.hot&&f.hot[0]==i&&f.hot[1]==j)cl+=' hot';if(x==null&&(rx(i)||cx(j)))cl+=' dim';
  h+=`<td class="${cl}"><small>c=${c}</small>${sg}${x!=null?`<b>${x}</b>`:f.dl&&f.dl[i][j]!=null?`<em>Δ=${+f.dl[i][j].toFixed(2)}</em>`:''}</td>`});
  h+=`<th>${q.S[i]}${rem?` · ${rem.s[i]}`:''}</th>${pen?`<td class="${pen.type=='r'&&pen.idx==i?'max':''}">${pen.rp[i]??'–'}</td>`:''}${f.u?`<th>${f.u[i]}</th>`:''}</tr>`});
 if(pen)h+=`<tr><th>Column penalty</th>${pen.cp.map((p,j)=>`<td class="${pen.type=='c'&&pen.idx==j?'max':''}">${p??'–'}</td>`).join('')}<td colspan=2></td></tr>`;
 if(f.v)h+=`<tr><th>v</th>${f.v.map(x=>`<th>${x}</th>`).join('')}<th colspan=${nc-q.n-1}></th></tr>`;return h+'</table>'}
// Network diagram: warehouses (left) -> customers (right). Grey dashed = unused route (with cost), teal = shipped (thickness = units)
function net(q,X,hl){const m=q.m,n=q.n,W=560,H=Math.max(m,n)*70+30,ys=(i,t)=>20+(i+.5)*(H-30)/t,x1=145,x2=W-145;
 const mx=Math.max(1,...X.flat().map(x=>x||0));let s=`<svg viewBox="0 0 ${W} ${H}" width="100%" style="min-height:${H*0.7}px">`,lab='';
 q.C.forEach((r,i)=>r.forEach((c,j)=>{const a=ys(i,m),b=ys(j,n);
  s+=`<line x1="${x1}" y1="${a}" x2="${x2}" y2="${b}" stroke="#aab6b2" stroke-width="1" stroke-dasharray="4 4"/>`;
  lab+=`<text x="${x1+(x2-x1)*.22}" y="${a+(b-a)*.22-3}" text-anchor="middle" style="fill:#7b8a85;font-size:11px">${c}</text>`}));
 X.forEach((r,i)=>r.forEach((x,j)=>{if(x>0){const a=ys(i,m),b=ys(j,n),hot=hl&&hl[0]==i&&hl[1]==j;
  s+=`<line x1="${x1}" y1="${a}" x2="${x2}" y2="${b}" stroke="${hot?'#e08a00':'#0b6e6e'}" stroke-width="${2+9*x/mx}" stroke-linecap="round"/>`;
  lab+=`<text x="${(x1+x2)/2+(j-i)*8}" y="${(a+b)/2-5}" text-anchor="middle" style="font-weight:700;font-size:14px;paint-order:stroke;stroke:#f5f6f4;stroke-width:4px">${x}</text>`}}));
 q.src.forEach((t,i)=>s+=`<rect x="8" y="${ys(i,m)-20}" width="137" height="40" rx="6" fill="#17222b"/><text x="76" y="${ys(i,m)-3}" text-anchor="middle" style="fill:#fff;font-size:13px;font-weight:600">${t.slice(0,16)}</text><text x="76" y="${ys(i,m)+13}" text-anchor="middle" style="fill:#a9c4c4;font-size:11px">supply ${q.S[i]}</text>`);
 q.dst.forEach((t,j)=>s+=`<rect x="${x2}" y="${ys(j,n)-20}" width="137" height="40" rx="6" fill="#fff" stroke="#0b6e6e" stroke-width="2"/><text x="${x2+68}" y="${ys(j,n)-3}" text-anchor="middle" style="font-size:13px;font-weight:600">${t.slice(0,16)}</text><text x="${x2+68}" y="${ys(j,n)+13}" text-anchor="middle" style="fill:#5d6b76;font-size:11px">demand ${q.D[j]}</text>`);
 return s+lab+`<text x="${W/2}" y="${H-2}" text-anchor="middle" style="fill:#5d6b76;font-size:11px">grey dashed = unused route (cost per unit) · teal = shipped units</text></svg>`}
function bars(l,v,cols,fmt=x=>x){const mx=Math.max(...v)*1.15,W=520;let s=`<svg viewBox="0 0 ${W} ${l.length*38+10}" width="100%">`;
 l.forEach((t,i)=>{const w=(W-190)*v[i]/mx;s+=`<text x="0" y="${i*38+24}">${t}</text><rect x="170" y="${i*38+8}" width="${w}" height="24" fill="${cols[i]}"/><text x="${175+w}" y="${i*38+25}">${fmt(v[i])}</text>`});return s+'</svg>'}
/* ---------- tabs ---------- */
const TABS=['Problem & model','Data','Step-by-step','Results','What-if','Comparison & limits'];
$('#nav').innerHTML=TABS.map((t,i)=>`<button onclick="tab(${i})">${t}</button>`).join('');
function tab(i){document.querySelectorAll('section').forEach((s,k)=>s.classList.toggle('on',k==i));document.querySelectorAll('nav button').forEach((b,k)=>b.classList.toggle('on',k==i));if(i==4)what()}
/* ---------- inputs ---------- */
function drawInputs(){let h='<table class="in"><tr><th></th>'+P.dst.map((t,j)=>`<th><input type=text value="${t}" onchange="P.dst[${j}]=this.value;go()"></th>`).join('')+'<th>Supply</th></tr>';
 P.C.forEach((r,i)=>{h+=`<tr><th><input type=text value="${P.src[i]}" onchange="P.src[${i}]=this.value;go()"></th>`+r.map((c,j)=>`<td><input type=number min=0 value="${c}" onchange="P.C[${i}][${j}]=+this.value;go()"></td>`).join('')+`<td><input type=number min=0 value="${P.S[i]}" onchange="P.S[${i}]=+this.value;go()"></td></tr>`});
 h+='<tr><th>Demand</th>'+P.D.map((d,j)=>`<td><input type=number min=0 value="${d}" onchange="P.D[${j}]=+this.value;go()"></td>`).join('')+`<th>${sum(P.S)} / ${sum(P.D)}</th></tr></table><p class=hint>Cell = delivery cost per unit (AED). Total supply ${sum(P.S)}, total demand ${sum(P.D)}${sum(P.S)!=sum(P.D)?' → a dummy node will be added.':' → balanced.'}</p>`;$('#inputs').innerHTML=h}
function resize(a,b){if(a>0&&P.S.length<6){P.src.push('Warehouse '+(P.S.length+1));P.S.push(50);P.C.push(P.D.map(()=>10))}
 if(a<0&&P.S.length>2){P.src.pop();P.S.pop();P.C.pop()}
 if(b>0&&P.D.length<6){P.dst.push('Customer '+(P.D.length+1));P.D.push(50);P.C.forEach(r=>r.push(10))}
 if(b<0&&P.D.length>2){P.dst.pop();P.D.pop();P.C.forEach(r=>r.pop())}go()}
function reset(){P=DEF();go()}
/* ---------- formulation text ---------- */
function formulation(){const m=P.S.length,n=P.D.length;
 $('#dv').innerHTML=`x<sub>ij</sub> = units shipped from warehouse <i>i</i> (1…${m}) to customer <i>j</i> (1…${n}), x<sub>ij</sub> ≥ 0.<br>${m*n} variables.`;
 $('#obj').innerHTML=`Minimize Z = Σ<sub>i</sub> Σ<sub>j</sub> c<sub>ij</sub> x<sub>ij</sub><br>c<sub>ij</sub> = cost per unit on route i→j`;
 $('#con').innerHTML=`Supply: Σ<sub>j</sub> x<sub>ij</sub> ≤ s<sub>i</sub> (${m} constraints)<br>Demand: Σ<sub>i</sub> x<sub>ij</sub> = d<sub>j</sub> (${n} constraints)<br>Non-negativity: x<sub>ij</sub> ≥ 0`;
 const sp=P.S.map((s,i)=>`x<sub>${i+1}1</sub>+…+x<sub>${i+1}${n}</sub> ≤ ${s}`).join('<br>'),dp=P.D.map((d,j)=>`x<sub>1${j+1}</sub>+…+x<sub>${m}${j+1}</sub> = ${d}`).join('<br>');
 $('#lp').innerHTML=`Min Z = ${P.C.flat().slice(0,4).map((c,k)=>`${c}x<sub>${Math.floor(k/n)+1}${k%n+1}</sub>`).join(' + ')} + …<br>s.t. ${sp}<br>${dp}<br>x<sub>ij</sub> ≥ 0`}
/* ---------- steps ---------- */
const NAMES={nwc:'Northwest Corner',lcm:'Least Cost',vam:"Vogel's Approximation (VAM)",modi:'MODI (u-v) optimization'};
const RULES={nwc:'<ol><li>Start at the top-left (north-west) cell.</li><li>Allocate min(supply, demand).</li><li>Cross out the used-up row (move down) or column (move right).</li><li>Repeat until all supply and demand are used.</li></ol>Fast, but it <b>ignores costs</b>, so the start is usually expensive.',
lcm:'<ol><li>Find the cell with the smallest cost (not crossed out).</li><li>Allocate as much as possible: min(supply, demand).</li><li>Cross out the used-up row or column.</li><li>Repeat until everything is allocated.</li></ol>Uses costs, but only one cell at a time, so it can still miss the best plan.',
vam:'<ol><li>For every row and column: <b>penalty = 2nd smallest cost − smallest cost</b>.</li><li>Pick the row/column with the <b>largest penalty</b> (the costliest to postpone).</li><li>Allocate min(supply, demand) to the cheapest cell in that line.</li><li>Cross out, recompute penalties, repeat.</li></ol>Usually gives a start at or very near the optimum.',
modi:'<ol><li><b>Step 1:</b> from basic cells solve u<sub>i</sub> + v<sub>j</sub> = c<sub>ij</sub> (set u<sub>1</sub>=0).</li><li><b>Step 2:</b> for empty cells compute Δ = c − u − v.</li><li><b>Step 3:</b> if all Δ ≥ 0 → <b>optimal</b>. Otherwise the most negative Δ enters; draw the closed loop (+,−,+,−…).</li><li><b>Step 4:</b> θ = smallest value on − cells; add θ on +, subtract on −. Repeat.</li></ol>'};
function frames(){const{q,ini,its}=R;F=[];const E=q.C.map(r=>r.map(()=>null));
 if(METH!='modi'){F.push({t:`${NAMES[METH]} – rule`,desc:RULES[METH],X:E,rem:{s:q.S,d:q.D},c:0});
  ini.st.forEach((s,k)=>F.push({t:`${NAMES[METH]} – allocation ${k+1}`,desc:s.why,X:s.X,hot:[s.i,s.j],rem:{s:s.s,d:s.d},pen:s.pen,c:cost(q,s.X)}));
  const terms=[];ini.X.forEach((r,i)=>r.forEach((x,j)=>{if(x>0)terms.push(`${q.C[i][j]}×${x}`)}));
  F.push({t:'Initial feasible solution & its cost',desc:`Total cost = ${terms.join(' + ')} = <b>${R.c0}</b>.<br>Basic cells = ${q.m+q.n-1} (m+n−1) ✔${ini.zeros.length?`<br>Degenerate zero(s) added: ${ini.zeros.join(', ')}.`:''}<br>Feasible, but not necessarily optimal → go to the <b>MODI</b> tab to improve it.`,X:ini.X,c:R.c0})}
 else{F.push({t:'MODI – rule',desc:`Starting solution: <b>${NAMES[$('#mstart').value]}</b>, cost <b>${R.c0}</b>.${RULES.modi}`,X:ini.X,c:R.c0});
  its.forEach((r,k)=>{const n=`Iteration ${k+1}`,fs=`${r.cost}`;
   F.push({t:`${n} · Step 1: find u and v`,desc:`Each basic (allocated) cell must satisfy u<sub>i</sub> + v<sub>j</sub> = c<sub>ij</sub>:<ul>${r.eqs.map(e=>`<li>${e}</li>`).join('')}</ul>`,X:r.X,u:r.u,v:r.v,c:r.cost});
   F.push({t:`${n} · Step 2: opportunity cost Δ = c − u − v`,desc:`Δ is computed for every empty cell: how much total cost changes per unit if we start using that route. ${r.e?'Negative Δ means the plan can still be improved.':'<b>No negative Δ → this solution is OPTIMAL.</b>'}`,X:r.X,u:r.u,v:r.v,dl:r.d,c:r.cost});
   if(r.e){const dm=r.d[r.e[0]][r.e[1]];
    F.push({t:`${n} · Step 3: entering cell and closed loop`,desc:`Most negative Δ = <b>${+dm.toFixed(2)}</b> at ${q.src[r.e[0]]} → ${q.dst[r.e[1]]} (entering, amber). Loop signs: + − + −. θ = smallest value on the − cells = <b>${r.th}</b>.`,X:r.X,u:r.u,v:r.v,L:r.L,c:r.cost});
    F.push({t:`${n} · Step 4: shift θ = ${r.th}`,desc:`Add θ on + cells, subtract on − cells. The cell that reached 0 (${q.src[r.lv[0]]} → ${q.dst[r.lv[1]]}) leaves. Cost change = Δ × θ = ${+dm.toFixed(2)} × ${r.th} = <b>${+(dm*r.th).toFixed(2)}</b>, new cost = <b>${its[k+1].cost}</b>.`,X:its[k+1].X,c:its[k+1].cost})}});
  const L=its[its.length-1];F.push({t:'Optimal solution',desc:`All Δ ≥ 0, so no cheaper plan exists. Cost went from <b>${R.c0}</b> to <b>${R.cf}</b> (saving ${R.c0-R.cf}) in ${its.length-1} iteration(s).`,X:L.X,c:R.cf})}
 $('#sl').max=F.length-1;fi=Math.min(fi,F.length-1)}
function showF(){const f=F[fi],q=R.q;$('#sl').value=fi;$('#ftitle').textContent=`Step ${fi+1}/${F.length}: ${f.t}`;$('#fdesc').innerHTML=f.desc;
 $('#ftbl').innerHTML=tbl(q,f.X,f);$('#fnet').innerHTML=net(q,f.X,f.hot||(f.L&&f.L[0]));$('#fcost').textContent='Total cost = '+f.c}
/* ---------- results ---------- */
function results(){const{q,Xf,c0,cf,its}=R,sv=c0-cf,pct=c0?(100*sv/c0).toFixed(1):0;
 $('#kpis').innerHTML=`<div class=kpi class="r"><span>Cost before (initial)</span><b>${c0}</b></div><div class="kpi"><span>Cost after (optimal)</span><b>${cf}</b></div><div class="kpi g"><span>Saving</span><b>${sv} (${pct}%)</b></div><div class="kpi"><span>MODI iterations</span><b>${its.length-1}</b></div>`;
 $('#otbl').innerHTML=tbl(q,Xf.map(r=>r.map(x=>x||null)),{});
 const rt=[];Xf.forEach((r,i)=>r.forEach((x,j)=>{if(x>0)rt.push(`<tr><td>${q.src[i]} → ${q.dst[j]}</td><td>${x}</td><td>${q.C[i][j]}</td><td>${x*q.C[i][j]}</td></tr>`)}));
 $('#routes').innerHTML=`<table><tr><th>Route</th><th>Units</th><th>Cost/unit</th><th>Subtotal</th></tr>${rt.join('')}<tr><th colspan=3>Total</th><th>${cf}</th></tr></table>`;
 $('#onet').innerHTML=net(q,Xf);const last=its[its.length-1],unused=[];
 last.d.forEach((r,i)=>r.forEach((d,j)=>{if(d!=null)unused.push({i,j,d})}));unused.sort((a,b)=>a.d-b.d);
 const ties=unused.filter(x=>Math.abs(x.d)<1e-9).length,u2=unused.filter(x=>x.d>1e-9).slice(0,3);
 $('#interp').innerHTML=`<ul><li>The cheapest plan ships <b>${Xf.flat().filter(x=>x>0).length} routes</b> for a total of <b>${cf}</b>. Starting from the ${NAMES[initM()]} solution (${c0}), optimization saves <b>${sv}</b> (${pct}%).</li>
 <li><b>Why optimal?</b> Every unused route has reduced cost Δ ≥ 0: sending even one unit on it would not lower cost.${ties?` ${ties} unused route(s) have Δ = 0, so alternative optimal plans exist.`:''}</li>
 ${u2.length?`<li><b>Closest unused routes:</b> ${u2.map(x=>`${q.src[x.i]}→${q.dst[x.j]} becomes attractive only if its cost drops by more than ${+x.d.toFixed(2)}`).join('; ')}.</li>`:''}
 ${q.src.concat(q.dst).some(n=>n.startsWith('Dummy'))?'<li>The <b>dummy</b> node absorbs the imbalance: units "shipped" to/from it are unused stock or unmet demand and cost nothing.</li>':''}
 <li>Business meaning: use this plan to dispatch stock; the shadow values u, v show how the cost of one extra unit differs between locations.</li></ul>`}
/* ---------- what-if ---------- */
function whatOpts(){let o='';P.C.forEach((r,i)=>r.forEach((_,j)=>o+=`<option value="c.${i}.${j}">Cost ${P.src[i]} → ${P.dst[j]}</option>`));
 P.S.forEach((_,i)=>o+=`<option value="s.${i}.0">Supply of ${P.src[i]}</option>`);P.D.forEach((_,j)=>o+=`<option value="d.0.${j}">Demand of ${P.dst[j]}</option>`);const old=$('#wp').value;$('#wp').innerHTML=o;if(old)$('#wp').value=old;if(!$('#wp').value)$('#wp').selectedIndex=0}
function withVal(t,i,j,v){const p=JSON.parse(JSON.stringify(P));if(t=='c')p.C[i][j]=v;if(t=='s')p.S[i]=v;if(t=='d')p.D[j]=v;return p}
function what(){const[t,i,j]=$('#wp').value.split('.');const I=+i,J=+j,base=t=='c'?P.C[I][J]:t=='s'?P.S[I]:P.D[J];
 const lo=0,hi=t=='c'?Math.max(20,base*2):Math.ceil(base*2),sl=$('#ws');sl.min=lo;sl.max=hi;if(sl.dataset.k!=$('#wp').value){sl.value=base;sl.dataset.k=$('#wp').value}
 const v=+sl.value;$('#wv').textContent=`${v} (base ${base})`;const r=solve(withVal(t,I,J,v),'vam'),b=R.cf;
 $('#wk').innerHTML=`<div class=kpi><span>Optimal cost at ${v}</span><b>${r.cf}</b></div><div class="kpi ${r.cf>b?'r':'g'}"><span>Change vs base</span><b>${r.cf-b>0?'+':''}${r.cf-b}</b></div>`;
 $('#wt').innerHTML=tbl(r.q,r.Xf.map(x=>x.map(y=>y||null)));
 const pts=[];const step=Math.max(1,Math.round((hi-lo)/24));for(let x=lo;x<=hi;x+=step)pts.push([x,solve(withVal(t,I,J,x),'vam').cf]);
 const ys=pts.map(p=>p[1]),y0=Math.min(...ys),y1=Math.max(...ys)||1,W=520,H=260,X=x=>40+(W-60)*(x-lo)/(hi-lo||1),Y=y=>H-30-(H-60)*(y-y0)/((y1-y0)||1);
 $('#wc').innerHTML=`<svg viewBox="0 0 ${W} ${H}" width="100%"><polyline fill="none" stroke="#0b6e6e" stroke-width="2.5" points="${pts.map(p=>X(p[0])+','+Y(p[1])).join(' ')}"/><circle cx="${X(v)}" cy="${Y(r.cf)}" r="6" fill="#e08a00"/><text x="40" y="14">Optimal cost vs parameter (min ${y0}, max ${y1})</text><text x="${W/2}" y="${H-6}" text-anchor="middle">parameter value</text></svg>`;
 $('#wn').innerHTML=t=='c'?`Reading: a flat part means the route is not used (cost can rise freely); a slope means each extra AED on this route raises total cost by the units shipped on it. The kink shows where the optimal plan switches routes.`:`Reading: changing ${t=='s'?'supply':'demand'} shifts the whole plan; if total supply &lt; demand a dummy warehouse represents unmet demand.`}
$('#wp').onchange=()=>{$('#ws').dataset.k='';what()};$('#ws').oninput=what;
$('#wb').onclick=()=>{const[t,i,j]=$('#wp').value.split('.');if(t=='c'){$('#ws').value=Math.min(+$('#ws').max,+$('#ws').max);what()}};
/* ---------- comparison ---------- */
function compare(){const ms=[['nwc','Northwest Corner'],['lcm','Least Cost'],['vam','Vogel (VAM)']],rs=ms.map(([k])=>solve(P,k));
 let h='<table><tr><th>Initial method</th><th>Initial cost</th><th>MODI iterations</th><th>Optimal cost</th><th>Extra cost vs optimal</th></tr>';
 rs.forEach((r,i)=>h+=`<tr><td>${ms[i][1]}</td><td>${r.c0}</td><td>${r.its.length-1}</td><td>${r.cf}</td><td>${r.c0-r.cf} (${r.cf?(100*(r.c0-r.cf)/r.cf).toFixed(1):0}%)</td></tr>`);h+='</table>';
 const best=rs[0].cf;$('#cmp').innerHTML=`<div class=card><h3>Non-optimal vs optimized solutions</h3>${h}<br>${bars([...ms.map(m=>m[1]+' (initial)'),'Optimal (MODI)'],[...rs.map(r=>r.c0),best],['#c8453b','#c8453b','#c8453b','#0b6e6e'])}
 <p>All three methods reach the same optimal cost (<b>${best}</b>). Northwest Corner ignores costs, so it usually starts worst; VAM uses penalties and usually starts closest to the optimum, needing the fewest MODI iterations.</p></div>`}
/* ---------- control ---------- */
function seg(){$('#seg').innerHTML=['nwc','lcm','vam','modi'].map((k,i)=>`<button class="seg ${METH==k?'on':''}" onclick="METH='${k}';fi=0;go()">${i+1}. ${NAMES[k]}</button>`).join('');$('#startl').style.display=METH=='modi'?'':'none'}
function go(){seg();drawInputs();formulation();R=solve(P,initM());frames();showF();results();compare();whatOpts()}
$('#mstart').onchange=()=>{fi=0;go()};$('#prev').onclick=()=>{fi=Math.max(0,fi-1);showF()};$('#next').onclick=()=>{fi=Math.min(F.length-1,fi+1);showF()};
$('#sl').oninput=e=>{fi=+e.target.value;showF()};
$('#play').onclick=()=>{if(timer){clearInterval(timer);timer=null;$('#play').textContent='▶ Play';return}$('#play').textContent='⏸ Pause';if(fi>=F.length-1)fi=0;
 timer=setInterval(()=>{if(fi>=F.length-1){clearInterval(timer);timer=null;$('#play').textContent='▶ Play';return}fi++;showF()},1800)};
tab(0); // always open the Problem tab first
try{go()}catch(e){document.querySelector('main').insertAdjacentHTML('afterbegin','<div class="card" style="border-color:#c8453b"><b>Script error:</b> '+e.message+'<br>Make sure index.html, style.css and app.js are all the latest versions in the same folder, then press Ctrl+Shift+R.</div>');console.error(e)}
