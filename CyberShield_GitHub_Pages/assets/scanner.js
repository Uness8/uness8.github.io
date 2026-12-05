const ROOT = new URL('./model/', import.meta.url);
const BASE_NAMES = 59, DOMAIN_NAMES = 29, EXTRA_NAMES = 28, REGIONAL_NAMES = 10;
const SUSP = ['login','verify','account','update','secure','password','confirm','wallet','bank','signin','reset','billing','payment','support','auth','webscr','recovery'];
const BRANDS = ['google','microsoft','paypal','apple','amazon','facebook','instagram','netflix','whatsapp','dhl','ebay','chase','outlook','office365'];
const EXTENSIONS=['.php','.asp','.aspx','.jsp','.html','.htm','.exe','.zip','.js'];
const REDIRECT=new Set(['url','u','redirect','redirect_uri','redirect_url','next','return','returnurl','return_url','continue','destination','dest','target','to','link','goto','callback','r']);
const LOGIN=['login','signin','sign-in','account','password','verify','auth','reset','security','confirm','payment','billing'];
const STATIC=new Set(['.css','.png','.jpeg','.jpg','.svg','.ico','.webp','.woff','.js','.json','.txt','.xml']);
const DOC=new Set(['.pdf','.doc','.docx','.xls','.xlsx','.ppt','.pptx','.odt']);
let cache;
async function bytes(file,gzip=true){const r=await fetch(new URL(file,ROOT));if(!r.ok)throw Error('Model asset unavailable: '+file);let b=await r.arrayBuffer();if(gzip){const ds=new DecompressionStream('gzip');b=await new Response(new Blob([b]).stream().pipeThrough(ds)).arrayBuffer()}return b}
async function load(){if(cache)return cache;const [manifest,index,fb,pb,frequency]=await Promise.all([
 fetch(new URL('manifest.json',ROOT)).then(r=>r.json()),fetch(new URL('forest-index.json',ROOT)).then(r=>r.json()),bytes('forest.bin.gz'),bytes('projection.bin.gz'),bytes('frequencies.bin.gz')]);
 const n=index.nodes, features=new Int16Array(n),left=new Uint16Array(n),right=new Uint16Array(n),threshold=new Float64Array(n),prob=new Float32Array(n),dv=new DataView(fb);
 for(const [start,count] of index.trees){const o=start*20;for(let i=0;i<count;i++){features[start+i]=dv.getInt16(o+i*2,true);left[start+i]=dv.getUint16(o+count*2+i*2,true);right[start+i]=dv.getUint16(o+count*4+i*2,true);threshold[start+i]=dv.getFloat64(o+count*8+i*8,true);prob[start+i]=dv.getFloat32(o+count*16+i*4,true)}}
 const projection=new Float32Array(pb), freq=new Float32Array(frequency);
 const vocab=manifest.vocabulary, vocabMap={};let at=BASE_NAMES+DOMAIN_NAMES+EXTRA_NAMES;
 for(const family of Object.keys(vocab).sort()){vocabMap[family]=new Map(vocab[family].map((term,i)=>[term,at+i]));at+=vocab[family].length}
 cache={...manifest,manifest,index,features,left,right,threshold,prob,projection,freq,vocabMap,tokenEnd:at};return cache;
}
const asUrl=s=>new URL(/^[a-z][a-z0-9+.-]*:\/\//i.test(s)?s:'http://'+s);
function rawPath(raw){const body=raw.replace(/^https?:\/\//i,''),i=body.search(/[/?#]/);if(i<0)return '';const rest=body.slice(i);return rest.startsWith('/')?rest.split(/[?#]/,1)[0]:''}
function registered(host,m){
 const labels=host.toLowerCase().replace(/\.$/,'').split('.'); if(!host||host.includes(':')||/^\d+(?:\.\d+){3}$/.test(host))return 'ip:'+host;
 let best=1;
 for(let i=0;i<labels.length;i++){
  const tail=labels.slice(i).join('.');
  if(m.exceptions.includes(tail)){best=labels.length-i-1;break}
  if(m.psl.includes(tail))best=Math.max(best,labels.length-i);
  if(i>0&&m.wild.includes(tail))best=Math.max(best,labels.length-i+1);
 }
 return labels.slice(-Math.min(labels.length,best+1)).join('.');
}
const count=(s,re)=>[...s.matchAll(re)].length;
function entropy(s){if(!s)return 0;const c=new Map();for(const x of s)c.set(x,(c.get(x)||0)+1);let e=0;for(const n of c.values()){const p=n/s.length;e-=p*Math.log2(p)}return e}
const words=s=>s.match(/[a-z]{2,24}/g)||[];
function murmur3(str){const b=new TextEncoder().encode(str);let h=0,i=0;const rot=(x,r)=>(x<<r)|(x>>>(32-r));while(i+4<=b.length){let k=(b[i]|b[i+1]<<8|b[i+2]<<16|b[i+3]<<24)>>>0;i+=4;k=Math.imul(k,0xcc9e2d51);k=rot(k,15);k=Math.imul(k,0x1b873593);h^=k;h=rot(h,13);h=(Math.imul(h,5)+0xe6546b64)>>>0}let k=0;switch(b.length-i){case 3:k^=b[i+2]<<16;case 2:k^=b[i+1]<<8;case 1:k^=b[i];k=Math.imul(k,0xcc9e2d51);k=rot(k,15);k=Math.imul(k,0x1b873593);h^=k}h^=b.length;h^=h>>>16;h=Math.imul(h,0x85ebca6b);h^=h>>>13;h=Math.imul(h,0xc2b2ae35);h^=h>>>16;return h>>>0}
function hashed(text,binary=false,norm=false){const s=text.toLowerCase(), map=new Map(), a=Array.from(s);for(let n=3;n<=4;n++)for(let i=0;i+n<=a.length;i++){const k=Math.abs(murmur3(a.slice(i,i+n).join(''))|0)%8192;map.set(k,binary?1:(map.get(k)||0)+1)}if(norm){let sum=0;for(const x of map.values())sum+=x*x;const d=Math.sqrt(sum)||1;for(const [k,v] of map)map.set(k,v/d)}return map}
function ratio(a,b){return a/Math.max(1,b)}
function lexicalFeatures(raw, m){
 const p=asUrl(raw),host=p.hostname.toLowerCase().replace(/^\[|\]$/g,''),path=rawPath(raw),query=p.search.slice(1),fragment=p.hash.slice(1),reg=registered(host,m);
 const root=reg.startsWith('ip:')?'':reg.split('.')[0], suffix=reg.startsWith('ip:')?'':reg.split('.').slice(1).join('.'), sub=host.endsWith('.'+reg)?host.slice(0,-reg.length-1):'';
 const u=raw.trim().replace(/^['"]|['"]$/g,''), labels=host?host.split('.'):[], noScheme=u.replace(/^[^:]+:\/\//,'');
 const digit=count(u,/\d/g), letters=count(u,/[A-Za-z]/g), special=count(u,/[^A-Za-z0-9]/g), hostdig=count(host,/\d/g);
 const susHost=SUSP.reduce((n,x)=>n+Number(host.includes(x)),0), susAll=SUSP.reduce((n,x)=>n+Number(u.toLowerCase().includes(x)),0), brandHost=BRANDS.reduce((n,x)=>n+Number(host.includes(x)),0), brandAll=BRANDS.reduce((n,x)=>n+Number(u.toLowerCase().includes(x)),0);
 let port=Number(p.port)||0;const base=[u.length,host.length,path.length,query.length,fragment.length,Math.max(0,labels.length-2),digit,hostdig,letters,count(u,/[A-Z]/g),special,
 (u.match(/-/g)||[]).length,(host.match(/-/g)||[]).length,(u.match(/\./g)||[]).length,(host.match(/\./g)||[]).length,(u.match(/\//g)||[]).length,(u.match(/@/g)||[]).length,(u.match(/=/g)||[]).length,(u.match(/&/g)||[]).length,(u.match(/\?/g)||[]).length,(u.match(/%/g)||[]).length,(u.match(/_/g)||[]).length,(u.match(/#/g)||[]).length,(u.match(/:/g)||[]).length,(u.match(/~/g)||[]).length,(u.match(/\+/g)||[]).length,(u.match(/;/g)||[]).length,(u.match(/,/g)||[]).length,
 ratio(digit,u.length),ratio(special,u.length),ratio(hostdig,host.length),ratio((host.match(/-/g)||[]).length,host.length),entropy(host),entropy(u),Math.max(0,...(u.match(/\d+/g)||[]).map(x=>x.length)),Math.max(0,...(u.match(/[a-zA-Z]+/g)||[]).map(x=>x.length)),Number(p.protocol==='https:'),Number(/^\d+(?:\.\d+){3}$/.test(host)),Number(host.includes('xn--')),Number(!!port),Number(noScheme.split('/')[0].includes('@')),Number(/%[0-9a-f]{2}/i.test(u)),Number(path.includes('//')),susHost,susAll,brandHost,brandAll,Number(brandAll>0&&brandHost===0),Number(host.startsWith('www.')),labels.length,labels.at(-1)?.length||0,
 path.split('/').filter(Boolean).length,Number(EXTENSIONS.some(x=>path.toLowerCase().endsWith(x))),query?query.split('&').length:0,Number(host.includes('..')),Number(/[^\x00-\x7f]/.test(u)),port,ratio(digit,letters),Math.max(0,...labels.map(x=>x.length))];
 const pathLower=decodeSafe(path).toLowerCase(), parts=pathLower.split('/').filter(Boolean), lens=parts.map(x=>x.length), queryParts=query?query.split('&').slice(0,100):[], pairs=queryParts.map(x=>{const i=x.indexOf('=');return [decodeSafe(i<0?x:x.slice(0,i)),i<0?'':decodeSafe(x.slice(i+1))]}),keys=pairs.map(([k])=>k.toLowerCase()),ext=parts.length&&parts.at(-1).includes('.')?'.'+parts.at(-1).split('.').at(-1):'', wt=words(pathLower), root0=root.replace(/\d/g,'0');
 const extra=[ratio([...root].filter(c=>'aeiou'.includes(c)).length,root.length),Math.max(0,...(root.match(/\d+/g)||[]).map(x=>x.length)),ratio(new Set(root).size,root.length),count(root,/[a-z]+|[0-9]+/g),suffix.length,Math.max(0,...sub.split('.').map(x=>x.length)),count(root,/\d[a-z]|[a-z]\d/g),Math.max(0,...lens),parts.filter(s=>/\d/.test(s)).length,parts.filter(s=>/^[a-f0-9]{10,}$/.test(s)).length,ratio(lens.reduce((a,b)=>a+b,0),lens.length),wt.length,ratio(count(pathLower,/\d/g),pathLower.length),entropy(pathLower),Number(!!ext),Number(STATIC.has(ext)),Number(DOC.has(ext)),keys.length,Math.max(0,...pairs.map(x=>x[1].length)),ratio(count(query,/\d/g),query.length),path.length-decodeSafe(path).length,Math.log1p(fragment.length),Number(host===reg),ratio(host.replace(/\./g,'').length,labels.length),Number(path.endsWith('/')),Number(/^https?:\/\//i.test(raw)),Number(/[A-Z]/.test(path)),Number(keys.some(k=>['state','nonce','client_id','scope','response_type','redirect_uri','code_challenge'].includes(k)))];
 const domainExtra=domainFeatures(raw,p,host,reg,root,sub,path,query,m);
 const tokens={suf:suffix?[suffix]:[],r3:[],r4:[],sub:words(sub),path:wt,key:[],ext:ext&&ext.length<12?[ext]:[],pw3:[]};
 const bordered='^'+root0+'$'; for(let n=3;n<=4;n++)for(let i=0;i+n<=bordered.length;i++)tokens['r'+n].push(bordered.slice(i,i+n));
 for(const q of keys){if(q.length>1&&q.length<33)tokens.key.push(q.slice(0,32))}for(const w of wt.slice(0,30))for(let i=0;i+3<=w.length;i++)tokens.pw3.push(w.slice(i,i+3));
 const v=new Float32Array(m.tokenEnd);let at=0;for(const x of base)v[at++]=x;for(const x of domainExtra)v[at++]=x;for(const x of extra)v[at++]=x;
 for(const fam of Object.keys(tokens))for(const term of new Set(tokens[fam])){const i=m.vocabMap[fam]?.get(term);if(i!==undefined)v[i]=1}
 return {v,p,host,reg,root,sub,path,query,u};
}
function decodeSafe(s){try{return decodeURIComponent(s.replace(/%(?![\da-f]{2})/gi,'%25'))}catch{return s}}
function domainFeatures(raw,p,host,reg,root,sub,path,q,m){
 const lower=path.toLowerCase(),username=decodeSafe(p.username||'').toLowerCase(),rootBrand=BRANDS.filter(x=>root.includes(x)).length,subBrand=BRANDS.filter(x=>sub.includes(x)).length,hostBrand=BRANDS.filter(x=>host.includes(x)).length,pathBrand=BRANDS.filter(x=>lower.includes(x)).length;
 const params=new URLSearchParams(q), pars=[...params.entries()].slice(0,100);let nk=0,abs=0,off=0,same=0,missing=0;
 for(const [key,val] of pars){if(!REDIRECT.has(key.toLowerCase()))continue;nk++;let v=val.trim();if(v.startsWith('//'))v='https:'+v;if(/^https?:\/\//i.test(v)){abs++;try{const h=new URL(v).hostname.toLowerCase(),d=registered(h,m);if(d!==reg)off++;else same++}catch{}}else if(v&&(v.includes('/')||v.includes('.')))missing++}
 const suffix=reg.split('.').at(-1)||'';
 return [root.length,ratio(count(root,/\d/g),root.length),(root.match(/-/g)||[]).length,entropy(root),rootBrand, SUSP.filter(x=>root.includes(x)).length, LOGIN.filter(x=>root.includes(x)).length,sub.length,sub?sub.split('.').length:0,subBrand,SUSP.filter(x=>sub.includes(x)).length,Number(subBrand>0&&rootBrand===0),Number(hostBrand>0&&rootBrand===0),Number(pathBrand>0&&rootBrand===0),LOGIN.filter(x=>lower.includes(x)).length,Number(LOGIN.some(x=>host.includes(x))&&!LOGIN.some(x=>root.includes(x))),BRANDS.filter(x=>username.includes(x)).length,SUSP.filter(x=>username.includes(x)).length,nk,abs,off,same,missing,Number(/(?:https?:%3a|%2f%2f|www\.)/i.test(q)),suffix.length,ratio(new Set(root).size,root.length),Number(host.includes('www.')&&!host.startsWith('www.')),Number(/[^\x00-\x7f]/.test(host)),Number(/%[0-9a-f]{2}/i.test(path))];
}
function regionalModelInput(raw,host){
  const p=asUrl(raw),local=host.endsWith('.my');
  if(!local)return raw;
  let value=/^https?:\/\//i.test(raw)?raw:'https://'+raw;
  const noScheme=raw.replace(/^https?:\/\//i,''),slash=noScheme.indexOf('/'),hasPath=slash>=0;
  if(!hasPath&&!p.search&&!p.hash)value+='/';
  return value;
}
function regionalFeatures(url){
 const p=asUrl(url),host=p.hostname.toLowerCase().replace(/\.$/,''),local=host.endsWith('.my');
 const academic=new Set(['student','students','staff','library','perpustakaan','pelajar','elearning','learning','portal','admission','admissions','alumni','academic','akademik','faculty','fakulti']);
 const civic=new Set(['semakan','permohonan','perkhidmatan','bantuan','awam','lesen','kerajaan','cukai']),finance=new Set(['bank','banking','accounts','account','cards','savings','financing','pembiayaan','perbankan']),malay=new Set(['utama','laman','rasmi','hubungi','kami','maklumat','soalan','lazim','pengguna','log','masuk']);
 const wordAll=s=>s.match(/[a-z]+/g)||[],hw=new Set(wordAll(host)),pw=new Set(wordAll(rawPath(url).toLowerCase())), pathWords=[...pw];
 return [Number(local),Number(host.endsWith('.edu.my')),Number(host.endsWith('.gov.my')),Number(host.endsWith('.com.my')),
  [...hw].filter(x=>academic.has(x)).length,pathWords.filter(x=>academic.has(x)).length,pathWords.filter(x=>civic.has(x)).length,
  [...new Set([...hw,...pw])].filter(x=>finance.has(x)).length,pathWords.filter(x=>malay.has(x)).length,
  Number(/(?:^|&)(?:url|redirect|next|return|dest)[^=]*=(?:https?|%2f)/i.test(p.search.slice(1)))];
}
function hashParts(text,binary=false,norm=false){return hashed(text,binary,norm)}
function crc32(s){let crc=0xffffffff;for(const b of new TextEncoder().encode(s)){crc^=b;for(let j=0;j<8;j++)crc=(crc>>>1)^((crc&1)?0xedb88320:0)}return (crc^0xffffffff)>>>0}
function frequencyExtra(url,m){
 const p=asUrl(url),host=p.hostname.toLowerCase(),reg=registered(host,m),fold=crc32(reg)%8,route=(rawPath(url)+'?'+p.search.slice(1)).slice(0,650),parts=['^'+host+'$',route],out=[];
 for(let side=0;side<2;side++){
  const indexes=[...hashParts(parts[side],true,false).keys()],base=(side*8+fold)*8192;
  let positive=0,negative=0,leg=0,sum=0;
  for(const i of indexes){const c=m.freq[base+i],l=m.freq[131072+base+i];sum+=c;positive+=Math.max(0,c);negative+=Math.min(0,c);leg+=l}
  const n=Math.max(1,indexes.length);out.push(indexes.length?sum/n:0,indexes.length?positive/n:0,indexes.length?negative/n:0,indexes.length?leg/n:0);
 }
 return out;
}
function textVector(url,m){
 const p=asUrl(url),text=((p.hostname||'')+' '+(p.pathname||'/')+' '+p.search.slice(1)).slice(0,700),v=hashParts(text,false,true),out=new Float32Array(48);
 for(const [idx,x] of v)for(let j=0;j<48;j++)out[j]+=x*m.projection[j*8192+idx]
 return out;
}
function completeVector(raw,modelInput,m){
 const host=asUrl(modelInput).hostname.toLowerCase(),featureUrl=regionalModelInput(modelInput,host),{v,reg}=lexicalFeatures(featureUrl,m);
 // Lexical term vectors use the regional feature module's normalized input.
 const full=new Float32Array(492);full.set(v,0);full.set(regionalFeatures(featureUrl),m.tokenEnd);
 const text=textVector(featureUrl,m);full.set(text,m.tokenEnd+REGIONAL_NAMES);
 full.set(frequencyExtra(modelInput,m),m.tokenEnd+REGIONAL_NAMES+48);
 if(m.tokenEnd+REGIONAL_NAMES+56!==492)throw Error('This browser model expects 492 features.');
 return {vector:full,host,registered:reg,parsed:asUrl(raw)};
}
function forestTreeScores(v,m){const scores=[];for(const [start] of m.index.trees){let node=start;while(m.features[node]>=0){const f=m.features[node],child=v[f]<=m.threshold[node]?m.left[node]:m.right[node];node=start+child}scores.push(m.prob[node])}return scores}
function forestScore(v,m){const scores=forestTreeScores(v,m);return scores.reduce((a,b)=>a+b,0)/scores.length}
const dayMY=()=>new Intl.DateTimeFormat('en-CA',{timeZone:'Asia/Kuala_Lumpur',year:'numeric',month:'2-digit',day:'2-digit'}).format(new Date());
const current=(x,date)=>x&&x.checked<=date&&date<=x.review_by;
function sha256(s){return crypto.subtle.digest('SHA-256',new TextEncoder().encode(s)).then(b=>[...new Uint8Array(b)].map(x=>x.toString(16).padStart(2,'0')).join(''))}
function finalDecision(score,m){return score<=m.thresholds.legitimate_max?'LEGITIMATE':score>=m.thresholds.phishing_min?'PHISHING':'REVIEW'}
async function resolve(raw,host,registered,score,m,date){
 let decision=finalDecision(score,m),basis='forest';const pages=m.publishedPages, campuses=m.universityData;
 const u=asUrl(raw),explicit=/^https?:\/\//i.test(raw),clean=(!explicit||u.protocol==='https:')&&u.host.toLowerCase()===host&&!/[?#%@\\]/.test(raw)&&!u.pathname.includes('//')&&!u.pathname.includes(';');
 const key=clean?'https://'+host+(u.pathname||'/'):null, savedPage=key&&pages.pages[key];
 const pageValid=savedPage&&(savedPage.entry_checked&&savedPage.entry_review_by?savedPage.entry_checked<=date&&date<=savedPage.entry_review_by:current(pages,date));
 const page=pageValid?savedPage:null;
 const home=(!explicit||u.protocol==='https:')&&u.host.toLowerCase()===host&&['','/'].includes(u.pathname)&&!/[?#]/.test(raw);
 const corroborated=home&&m.corroborated.includes(registered)&&[registered,'www.'+registered].includes(host);
 if(decision==='REVIEW'&&corroborated){decision='LEGITIMATE';basis='forest_review_and_two_directory_matches'}
 const exactUpnmLibrary=page?.evidence==='verified_campus_service'&&page.org==='UPNM'&&page.canonical_url===key&&registered==='upnm.edu.my';
 const exactOfficialRecord=page&&['verified_official_homepage','verified_official_page'].includes(page.evidence)&&page.canonical_url===key;
 if(exactUpnmLibrary){decision='LEGITIMATE';basis='verified_campus_service'}
 else if(exactOfficialRecord){decision='LEGITIMATE';basis=page.evidence}
 else if(page&&decision==='REVIEW'&&(page.evidence!=='homepage_navigation'||score<.5)){decision='LEGITIMATE';basis='matched_published_page'}
 const listed=Object.values(campuses.services||{}).find(x=>x.url===key);
 const record=(campuses.checked<=date&&date<=campuses.review_by)&&listed;
 let uni=Object.entries(campuses.universities||{}).find(([,x])=>x.domain===registered)?.[0]||null;
 let campus={status:uni?'unlisted_page_on_campus_domain':'no_directory_match',university:uni,service:null,directory_current:current(campuses,date)};
 if(record){campus.status='listed_service';campus.service=record.category;if(decision==='REVIEW'){decision='LEGITIMATE';basis='forest_review_and_published_campus_service'}}
 const params=new URLSearchParams(u.search),path=u.pathname;
 const campusClaim=Object.entries(campuses.universities||{}).find(([code])=>code.length>=4&&host.includes(code.toLowerCase()));
 if(campusClaim&&!uni&&decision==='LEGITIMATE'){decision='REVIEW';basis='unconfirmed_campus_affiliation';campus.status='name_resemblance';campus.expected=campusClaim[0]}
 let advisory=null;
 if(m.advisories.as_of<=date&&date<=m.advisories.review_by){
  const variants=/^https?:\/\//i.test(raw)?[raw]:['https://'+raw,'http://'+raw];
  for(const variant of variants){const digest=await sha256(variant),found=m.advisories.records?.[digest];if(found){advisory=found;decision='PHISHING';basis='published_mycert_indicator';break}}
 }
 let incident=null,incidentStatus=null;
 const incidentVariants=reportVariants(raw);
 for(const variant of incidentVariants){const digest=await sha256(variant),found=m.incidents.hashes?.[digest];if(found){incident=found;break}}
 if(incident){if(current(m.incidents,date)){decision='PHISHING';basis='verified_incident';incidentStatus='current'}else{incidentStatus='dated';if(decision==='LEGITIMATE'){decision='REVIEW';basis='dated_incident'}}}
 return {decision,basis,campus,published_page:page||null,two_directory_homepage_match:corroborated,advisory,incidentStatus,incident};
}
function reportVariants(raw){const values=/^https?:\/\//i.test(raw)?[raw]:['https://'+raw,'http://'+raw];return values.map(value=>{const match=value.match(/^(https?):\/\/([^/?#]*)(.*)$/i);if(!match)return value;return match[1].toLowerCase()+'://'+match[2].toLowerCase()+(match[3]||'/')})}
async function validate(raw){if(typeof raw!=='string'||raw.length>2050)throw Error('Use a URL of up to 2,048 characters.');if(/[\u0000-\u001f\u007f\u00ad\u200b-\u200f\u202a-\u202e\u2060\ufeff]/u.test(raw))throw Error('The URL contains control or invisible characters.');const u=raw.trim();if(!u||u.length>2048||/\s|\\/.test(u)||/^\/\//.test(u)||/^['"<>]|['"<>]$/.test(u))throw Error('Enter one unambiguous HTTP or HTTPS URL.');if(/^[a-z][a-z0-9+.-]*:/i.test(u)&&!/^https?:\/\//i.test(u))throw Error('Only HTTP and HTTPS links are supported.');const p=asUrl(u),h=p.hostname.toLowerCase();if(!h||!h.includes('.')||h.endsWith('.local')||h.endsWith('.localhost')||h.endsWith('.internal'))throw Error('This public-web scanner needs a fully qualified public hostname.');if(p.username||p.password){}if(/^\d+(?:\.\d+){3}$/.test(h)){const q=h.split('.').map(Number);if(q[0]===10||q[0]===127||q[0]===0||q[0]>=224||q[0]===192&&q[1]===168||q[0]===172&&q[1]>=16&&q[1]<=31||q[0]===169&&q[1]===254)throw Error('Private or reserved IP addresses are outside the scanner’s public-web scope.')}if(h.includes(':'))throw Error('IP literal addresses are outside this public-web scanner’s supported scope.');return {raw:u,host:h};}
export async function scanUrls(urls,onProgress=()=>{}){
 const m=await load();if(!Array.isArray(urls)||!urls.length||urls.length>5)throw Error('Scan one to five URLs at a time.');const date=dayMY();
 return Promise.all(urls.map(async(raw,i)=>{
  const {raw:value,host}=await validate(raw);const modelInput=chooseModelInput(value,host,m,date);const {vector,registered}=completeVector(value,modelInput,m);const score=forestScore(vector,m);const out=await resolve(value,host,registered,score,m,date);
  onProgress(Math.round((i+1)/urls.length*100));
  return {url:value,host,registered_domain:registered,decision:out.decision,model_prediction:score>=.5?'PHISHING':'LEGITIMATE',forest_decision:finalDecision(score,m),phishing_score:score,basis:out.basis,campus:out.campus,published_page:out.published_page,two_directory_homepage_match:out.two_directory_homepage_match,mycert_advisory:out.advisory,incident_status:out.incidentStatus,incident:out.incident,model_version:m.version,date};
 }));
}
function chooseModelInput(raw,host,m,date){
 const p=asUrl(raw),explicit=/^https?:\/\//i.test(raw);
 if(!explicit&&current(m.publishedPages,date)){const key='https://'+host+(p.pathname||'/');if(m.publishedPages.pages?.[key])return key}
 return raw;
}
