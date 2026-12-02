import{readdirSync as D,readFileSync as R,writeFileSync as W,mkdirSync as M}from'fs'
let E=process.env,I=E.MAKEFUN_INPUT_DIR||'/input',O=E.MAKEFUN_OUTPUT_DIR||'/output',K=0,
G=(w,h,P,Q,U)=>{let N=w*h,v=new Int8Array(N).fill(-1),m=[0,1].map(_=>new Float64Array(N).fill(.5)),
ls=[...P.map((c,r)=>[[...Array(w)].map((_,i)=>r*w+i),c,0]),...Q.map((c,k)=>[[...Array(h)].map((_,i)=>i*w+k),c,1])],
[A,B,X]=[0,0,0].map(_=>new Float64Array(1e4)),fx=[],iq=new Uint8Array(w+h),
ln=([C,s,d],hd)=>{let n=C.length,L=s.length,o=m[d],q=m[1-d],lo=0,hi=0,g=L-2-n,t,p,a,b,x,u,e,y,pl,ph,c,s0,s1;
C.map((c,t,z)=>X[t]=(z=v[c])>=0?z:hd?.5:Math.min(.999,Math.max(.001,q[c])));
A[0]=1;for(t=1;t<=n;t++){pl=lo;ph=hi;lo=t+g>0?t+g:0;hi=t<L?t:L-1;K+=hi-lo+1;a=X[t-1];b=1-a;u=t*L;e=u-L;y=0;
for(p=lo;p<=hi;p++){x=p>pl?A[e+p-1]:0;if(!s[p]&&p<=ph)x+=A[e+p];x*=s[p]?a:b;A[u+p]=x;y+=x}if(!y)return-1;for(p=lo;p<=hi;p++)A[u+p]/=y}
for(p=lo;p<=hi;p++)B[n*L+p]=1;
for(t=n;t--;){pl=lo;ph=hi;lo=t+g>0?t+g:0;hi=t<L?t:L-1;K+=hi-lo+1;a=X[t];b=1-a;u=t*L;e=u+L;y=0;
for(p=lo;p<=hi;p++){x=!s[p]&&p>=pl?B[e+p]*b:0;if(p<ph)x+=B[e+p+1]*(s[p+1]?a:b);B[u+p]=x;y+=x}for(p=lo;p<=hi;p++)B[u+p]/=y}
for(t=1;t<=n;t++){c=C[t-1];if(v[c]>=0)continue;s0=s1=0;u=t*L;lo=t+g>0?t+g:0;hi=t<L?t:L-1;for(p=lo;p<=hi;p++){x=A[u+p]*B[u+p];s[p]?s1+=x:s0+=x}
if(!s1|!s0){v[c]=!s0;fx.push(c);continue}if(hd)continue;
a=X[t-1];s1/=a;s0/=1-a;o[c]=.5*o[c]+.5*(s1/(s1+s0))}},
sw=()=>{let z=fx.length;for(let l of ls)if(ln(l)<0)return-1;return fx.length-z},
st=k=>{for(;;){let r=sw();if(r<0)return 0;if(!r&--k<1)return 1}},
pq=cs=>{let q=[],ad=c=>{let r=c/w|0,k=h+c%w;iq[r]++||q.push(r);iq[k]++||q.push(k)},i=0;cs.map(ad);
for(;i<q.length;i++){iq[q[i]]=0;fx.length=0;if(ln(ls[q[i]],1)<0){for(;++i<q.length;)iq[q[i]]=0;return 0}fx.map(ad)}return 1},
pa=()=>{for(;;){let ch=0,c,k,sv,o1,o0,s1,bo;for(c=0;c<N;c++){if(v[c]>=0)continue;sv=v.slice();v[c]=1;o1=pq([c]);s1=v.slice();v.set(sv);v[c]=0;o0=pq([c]);
if(!o1|!o0){if(!o1&!o0)return 0;o0||v.set(s1);ch=1;continue}bo=[];for(k=0;k<N;k++)sv[k]<0&&s1[k]>=0&&s1[k]==v[k]?bo.push(k):v[k]=sv[k];
if(bo.length){ch=1;if(!pq(bo))return 0}}if(!ch)return 1}},
dp=o=>o&&v.filter(x=>x<0).length<301?pa():o,
S=K,k=[],ok=st(30),b,bc,bv,c,a,e,p,f;
for(;;){if(K-S>U)return;
if(ok){b=bc=-1;for(c=0;c<N;c++)if(v[c]<0){a=m[0][c];e=m[1][c];p=a*e/(a*e+(1-a)*(1-e));f=Math.abs(p-.5);if(f>bc){bc=f;b=c;bv=p>.5}}
if(b<0)return v;k.push([v.slice(),b,bv]);v[b]=bv}else{if(!(f=k.pop()))return;v.set(f[0]);v[f[1]]=1-f[2]}ok=dp(st(3))}},
J=D(I).sort().map(i=>{let l=(R(I+'/'+i+'/puzzle.txt')+'').split('\n').map(s=>s.split(' ').map(Number)),[w,h]=l[0],c=s=>[0,...s.filter(x=>x).flatMap(b=>[...Array(b).fill(1),0])];
return[i,w,h,l.slice(1,h+1).map(c),l.slice(h+1,h+w+1).map(c)]}).sort((a,b)=>a[1]*a[2]-b[1]*b[2]);
J.map(([i,w,h,P,Q],k)=>{let g=G(w,h,P,Q,(4e9-K)/(J.length-k)),s='',c=0;for(;c<w*h;)s+=(g?.[c]?'#':'.')+(++c%w?'':'\n');M(i=O+'/'+i,{recursive:!0});W(i+'/solution.txt',s)})
