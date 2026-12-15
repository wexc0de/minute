const http=require('node:http'), fs=require('node:fs'),z=require('node:zlib')
const base='https://transport.tallinn.ee/'
async function get(path,timeout=90000){
 const r=await fetch(base+path,{signal:AbortSignal.timeout(timeout)})
 if(!r.ok)throw Error(r.status)
 return Buffer.from(await r.arrayBuffer())
}
function archive(b){
 let files={},i=b.lastIndexOf(Buffer.from('504b0506','hex'))
 if(i<0)throw Error('ZIP')
 i=b.readUInt32LE(i+16)
 while(b.readUInt32LE(i)===0x02014b50){
 let n=b.readUInt16LE(i+28),p=b.readUInt32LE(i+42),m=b.readUInt16LE(i+10)
 p+=30+b.readUInt16LE(p+26)+b.readUInt16LE(p+28)
 let data=b.subarray(p,p+b.readUInt32LE(i+20))
 files[b.toString('utf8',i+46,i+46+n).split('/').pop()]=()=>m?z.inflateRawSync(data):data
 i+=46+n+b.readUInt16LE(i+30)+b.readUInt16LE(i+32)
 }
 return function rows(name,cb){
 if(!files[name+'.txt'])return
 let s=files[name+'.txt']().toString().trim(),h
 for(let line of s.matchAll(/[^\r\n]+/g)){
 let a=line[0].includes('"')?Array.from((line[0]+',').matchAll(/(?:"((?:[^"]|"")*)"|([^,]*)),/g),v=>v[1]?.replaceAll('""','"')??v[2]):line[0].split(',')
 if(!h)h=a
 else {let r={};h.forEach((k,j)=>r[k]=a[j]);cb(r)}
 }
 }
}
function parse(rows){
 let stops={},routes={},trips=new Map(),cal=[],ex=[],used=new Set()
 rows('calendar',r=>cal.push(r))
 rows('calendar_dates',r=>ex.push(r))
 rows('stops',r=>stops[r.stop_id]=[r.stop_name,+r.stop_lat,+r.stop_lon])
 rows('routes',r=>{if(+r.route_type===3||Math.floor(r.route_type/100)===7)routes[r.route_id]=r.route_short_name})
 rows('trips',r=>{if(routes[r.route_id])trips.set(r.trip_id,[routes[r.route_id],r.service_id,[]])})
 const sec=s=>s.split(':').reduce((a,b)=>a*60+Number(b),0)
 rows('stop_times',r=>{
 let t=trips.get(r.trip_id)
 if(t&&stops[r.stop_id]){
 used.add(r.stop_id)
 t[2].push([r.stop_id,sec(r.departure_time||r.arrival_time),+r.stop_sequence,sec(r.arrival_time||r.departure_time)])
 }})
 for(let t of trips.values())t[2].sort((a,b)=>a[2]-b[2])
 if(!used.size)throw Error('Peatused puuduvad')
 return {stops:Object.fromEntries([...used].map(k=>[k,stops[k]])),trips,cal,ex}
}
function plan(db,a,b,now=new Date()){
 let [y,m,d,h,min,s]=new Intl.DateTimeFormat('sv-SE',{timeZone:'Europe/Tallinn',dateStyle:'short',timeStyle:'medium'}).format(now).match(/\d+/g).map(Number)
 let start=h*3600+min*60+s
 let walk=p=>new Map(Object.entries(db.stops).map(([k,v])=>[k,Math.ceil(Math.hypot((p[0]-v[1])*111000,(p[1]-v[2])*56700)/1.1)]).filter(x=>x[1]<=900))
 let from=walk(a),to=walk(b),answers=[]
 for(let day of [-1,0,1]){
 let date=new Date(Date.UTC(y,m-1,d+day)),key=date.toISOString().slice(0,10).replaceAll('-',''),weekday='sunday monday tuesday wednesday thursday friday saturday'.split(' ')[date.getUTCDay()]
 let active=new Set(db.cal.filter(r=>r.start_date<=key&&r.end_date>=key&&+r[weekday]).map(r=>r.service_id))
 for(let r of db.ex)if(r.date===key)active[+r.exception_type===1?'add':'delete'](r.service_id)
 for(let [line,id,t] of db.trips.values()){
 if(!active.has(id)||!t.length||t.at(-1)[1]+day*86400<start)continue
 let best,entry
 for(let i=0;i<t.length;i++){
 let [k,time,,arr]=t[i],w=from.get(k),end=to.get(k),dep=time+day*86400-start
 if(entry&&end!=null){
 let eta=arr+day*86400-start+end
 if(!best||eta<best.eta)best={...entry,eta,end,j:i}
 }
 if(w!=null&&w<=dep&&(!entry||w<entry.w))entry={w,dep,i}
 }
 if(best)answers.push({...best,line,path:t.slice(best.i,best.j+1).map(x=>db.stops[x[0]]),dir:db.stops[t.at(-1)[0]][0]})
 }}
 return answers.sort((x,y)=>x.eta-y.eta||x.w-y.w).slice(0,8)
}
let db,gps=[],last=0
let catalog=require('./lines.json'),regional=[],received=0,socket
function allowed(n){return /^\d/.test(n)&&parseInt(n,10)<=199}
let cityPaths={},regionPaths={},shapeCache=new Map()
function urbanPaths(rows){
 let paths={},trips=new Map(),stops={},shapes={},lines=cityLines(rows)
 rows('stops',v=>stops[v.stop_id]=[v.stop_name,+v.stop_lat,+v.stop_lon])
 rows('shapes',v=>(shapes[v.shape_id]??=[]).push([+v.shape_pt_lat,+v.shape_pt_lon,+v.shape_pt_sequence]))
 for(let a of Object.values(shapes))a.sort((x,y)=>x[2]-y[2]).forEach(x=>x.pop())
 let seen=new Set()
 rows('trips',v=>{
 let n=v.route_id.split('_').at(-1),id=(v.route_id.includes('_tram_')?'t:':'b:')+n
 if(!lines[id]||seen.has(v.shape_id)||!shapes[v.shape_id])return
 seen.add(v.shape_id)
 let item={dir:v.trip_headsign,shape:shapes[v.shape_id],stops:[]}
 ;(paths[id]??=[]).push(item);trips.set(v.trip_id,item)
 })
 rows('stop_times',v=>{
 let a=trips.get(v.trip_id)
 if(a&&stops[v.stop_id])a.stops.push([...stops[v.stop_id],v.arrival_time.split(':').reduce((n,t)=>60*n+Number(t),0),+v.stop_sequence])
 })
 for(let a of trips.values())a.stops.sort((x,y)=>x[4]-y[4])
 return paths
}
function regionalPaths(raw){
 let [head,body]=raw.split('ti.loadRoutes'),stops={},paths={},n,type,lastName
 for(let line of head.split('\\n')){
 let a=line.split(';')
 lastName=a[5]||lastName;if(lastName&&+a[2])stops[a[0]]=[lastName,a[2]/100000,a[3]/100000]
 }
 for(let line of body.split('\\n')){
 let a=line.split(';');if(a.length<14)continue
 type=a[3]||type;n=a[0]||n
 if(type!=='regionalbus'||!allowed(n)||!a[13])continue
 let list=a[13].split(',').map(k=>stops[k]).filter(Boolean)
 if(list.length>1)(paths['r:'+n]??=[]).push({tag:a[8],dir:list.at(-1)[0],stops:list})
 }
 return paths
}
function decode(s){
 let i=0,y=0,x=0,out=[]
 function next(){let b,r=0,d=0;do{b=s.charCodeAt(i++)-63;r|=(b&31)<<d;d+=5}while(b>=32&&i<s.length);return r&1?~(r>>1):r>>1}
 while(i<s.length){y+=next();x+=next();out.push([y/1e5,x/1e5])}
 return out
}
async function pathsFor(id){
 if(!Object.hasOwn(catalog,id))return []
 if(!id.startsWith('r:'))return cityPaths[id]||[]
 let routes=regionPaths[id]||[],shapes=shapeCache.get(id)
 if(!shapes)try{
 let file=(await get('data/harju_regionalbus_'+encodeURIComponent(id.slice(2))+'.txt',6500)).toString().trim().split(/\r?\n/)
 shapes={}
 for(let i=0;i+2<file.length;i+=3)shapes[file[i]]=decode(file[i+1])
 shapeCache.set(id,shapes)
 }catch{}
 return routes.map(v=>({...v,shape:shapes?.[v.tag]}))
}
function regionLines(raw){
 let type='',num='',lines=new Map()
 let rows=raw.split('ti.loadRoutes')[1].split('\\n')
 for(let [i,row] of rows.entries()){
 let a=row.split(';')
 if(a.length<12)continue
 type=a[3]||type
 num=a[0]||num
 if(type==='regionalbus'&&allowed(num)&&a[10]&&/^[1-7]+$/.test(a[11])&&a[13]?.includes(',')&&/^[-0-9,]+$/.test(rows[i+1])&&!lines.has('r:'+num))lines.set('r:'+num,a[10])
 }
 return Object.fromEntries(lines)
}
function cityLines(rows,now=new Date()){
 let out={},services=new Map(),exceptions=new Map(),valid=new Set(),routes=new Set()
 let today=new Intl.DateTimeFormat('sv-SE',{timeZone:'Europe/Tallinn'}).format(now)
 rows('calendar',r=>services.set(r.service_id,r))
 rows('calendar_dates',r=>{
 if(!exceptions.has(r.service_id))exceptions.set(r.service_id,new Map())
 exceptions.get(r.service_id).set(r.date,r.exception_type)
 })
 for(let id of new Set([...services.keys(),...exceptions.keys()])){
 let r=services.get(id)
 for(let day=0;day<28;day++){
 let d=new Date(Date.parse(today)+day*86400000),key=d.toISOString().slice(0,10).replaceAll('-','')
 let ex=exceptions.get(id)?.get(key)
 let weekday='sunday monday tuesday wednesday thursday friday saturday'.split(' ')[d.getUTCDay()]
 if(ex?ex==='1':r&&r.start_date<=key&&key<=r.end_date&&+r[weekday]){valid.add(id);break}
 }
 }
 rows('trips',x=>{if(valid.has(x.service_id))routes.add(x.route_id)})
 rows('routes',x=>{
 let t=Number(x.route_type),k=t===3?'b':t===900||t===0?'t':null
 if(k&&routes.has(x.route_id))out[k+':'+x.route_short_name]=x.route_long_name
 })
 return out
}
function replaceLines(next,types){
 if(!Object.keys(next).length)return
 for(let id of Object.keys(catalog))if(types.includes(id[0]))delete catalog[id]
 Object.assign(catalog,next)
}
function known(vehicles){return vehicles.filter(v=>Object.hasOwn(catalog,v[4]+':'+v[0]))}
function convert(items,now=Date.now()){
 return items.flatMap(v=>{
 let n=String(v.trip?.routeShortName||'').trim(),p=v.position
 let ts=Number(v.updateTime)||Date.parse(v.updateTime)
 if(ts<1e11)ts*=1000
 if(!n||!p||!Number.isFinite(+p.latitude)||!Number.isFinite(+p.longitude)||Math.abs(now-ts)>120000)return []
 return [[n,+p.latitude,+p.longitude,v.trip?.headsign||'','r',String(v.trip?.tripId||v.deviceId||''),v.position.bearing]]
 })
}
function connect(){
 let ws=socket=new WebSocket('wss://wmb-public-api-peutk.eu-prod.ridango.cloud/ws/tenant/2/vehicle/locations')
 let start=Date.now()
 ws.onopen=()=>ws.send(JSON.stringify({regionId:2,topLeftCoordinates:{longitude:0,latitude:180},bottomRightCoordinates:{longitude:180,latitude:-180}}))
 ws.onmessage=e=>{try{
 let a=JSON.parse(e.data)
 if(Array.isArray(a)){regional=convert(a);received=Date.now()}
 }catch{}}
 let timer=setInterval(()=>{if(Date.now()-Math.max(start,received)>60000)ws.close()},15000)
 ws.onerror=()=>ws.close()
 ws.onclose=()=>{clearInterval(timer);setTimeout(connect,20000)}
}
async function loadRegion(){
 try{let raw=(await get('data/regional_data.js')).toString();replaceLines(regionLines(raw),'r');regionPaths=regionalPaths(raw);shapeCache.clear()}catch{}
 setTimeout(loadRegion,21600000)
}
function cityGPS(raw){
 return raw.split(/\r?\n/).map(x=>x.split(',')).filter(x=>['2','3'].includes(x[0])&&+x[3]>0).map(x=>[x[0]==='3'?'T'+x[1].replace(/^T/i,''):x[1],x[3]/1e6,x[2]/1e6,x[9]||'',x[0]==='3'?'t':'b',x[6],x[5]])
}
async function refresh(){
 try{let rows=archive(await get('data/gtfs.zip'));replaceLines(cityLines(rows),'bt');db=parse(rows);cityPaths=urbanPaths(rows);console.log('Sõiduplaan valmis')}
 catch(e){console.error(e.message)}
 setTimeout(refresh,db?21600000:60000)
}
async function track(){
 try{let raw=(await get('gps.txt')).toString()
 gps=cityGPS(raw)
 last=Date.now()}catch{}
 setTimeout(track,10000)
}
if(require.main===module){
 refresh();track();loadRegion();connect()
 const wifi=process.argv.includes('--wifi')
 const localIPs=Object.values(require('node:os').networkInterfaces()).flat().filter(a=>a.family==='IPv4'&&!a.internal&&/^(10\.|192\.168\.|172\.(1[6-9]|2[0-9]|3[01])\.)/.test(a.address))
 if(wifi&&!localIPs.length){console.log('Privaatset WiFi aadressi ei leitud.');process.exit(1)}
 const host=wifi?localIPs[0].address:'127.0.0.1'
 const server=http.createServer((req,res)=>{
 res.setHeader('Cache-Control','no-store')
 try{
 if(req.url==='/'){res.setHeader('Content-Type','text/html; charset=utf-8');return res.end(fs.readFileSync(__dirname+'/index.html'))}
 res.setHeader('Content-Type','application/json')
 if(req.url==='/place'&&req.method==='POST'){
 let raw=''
 req.on('data',v=>{if(raw.length<500)raw+=v})
 req.on('end',async()=>{
 try{
 let q=JSON.parse(raw).trim().slice(0,100)
 if(q.length<3)return res.end('[]')
 let url=new URL('https://photon.komoot.io/api/')
 url.search=new URLSearchParams({q,bbox:'24.4,59.2,25.1,59.6',limit:'12',lat:'59.437',lon:'24.753'})
 let j=await (await fetch(url,{signal:AbortSignal.timeout(6000)})).json()
 let out=[],seen=new Set()
 for(let item of j.features){
 let p=item.properties,[x,y]=item.geometry.coordinates
 if(!p.name||!p.osm_key||!Number.isFinite(y)||!Number.isFinite(x))continue
 let addr=[p.street,p.housenumber,p.district||p.city].filter(Boolean).join(' ')
 if(seen.has(p.name+addr))continue
 seen.add(p.name+addr);out.push([p.name,y,x,addr])
 }
 res.end(JSON.stringify(out))
 }catch{res.end('[]')}
 });return
 }
 if(req.url==='/address'&&req.method==='POST'){
 res.setHeader('Cache-Control','no-store')
 let raw=''
 req.on('data',c=>{if(raw.length<600)raw+=c})
 req.on('end',async()=>{
 try{
 let q=JSON.parse(raw).trim().slice(0,120)
 if(q.length<3)return res.end('[]')
 let url=new URL('https://inaadress.maaamet.ee/inaadress/gazetteer')
 url.searchParams.set('address',q)
 url.searchParams.set('results','30')
 let resp=await fetch(url,{signal:AbortSignal.timeout(9000)})
 let list=(await resp.json()).addresses||[],seen=new Set(),out=[]
 for(let a of list){
 let name=a.ipikkaadress||a.pikkaadress,y=+a.viitepunkt_b,x=+a.viitepunkt_l
 if(!name||seen.has(name)||!y||!x||a.ehakmk!='37')continue
 seen.add(name);out.push([name,y,x,a.omavalitsus==='Tallinn'?0:1])
 }
 out.sort((a,b)=>a[3]-b[3])
 res.end(JSON.stringify(out.slice(0,6).map(v=>v.slice(0,3))))
 }catch{res.writeHead(502).end()}
 })
 return
 }
 if(req.url.startsWith('/paths/')){
 let id=decodeURIComponent(req.url.slice(7))
 pathsFor(id).then(v=>res.end(JSON.stringify(v))).catch(()=>res.writeHead(503).end());return
 }
 if(req.url==='/lines')return res.end(JSON.stringify(catalog))
 if(req.url==='/gps'){
 let city=Date.now()-last<30000,region=Date.now()-received<45000
 return res.end(JSON.stringify({city,region,vehicles:known([...(city?gps:[]),...(region?regional:[])])}))
 }
 if(req.url==='/stops')return res.end(JSON.stringify(db?Object.values(db.stops):[]))
 if(req.url==='/plan'&&db&&req.method==='POST'){
 let body=''
 req.on('data',x=>{if(body.length<500)body+=x})
 req.on('end',()=>{try{let [a,b]=JSON.parse(body);res.end(JSON.stringify(plan(db,a,b)))}catch{res.writeHead(400).end()}})
 return
 }
 res.writeHead(404).end()
 }catch{res.writeHead(500).end()}
 })
 server.on('error',err=>{
 if(err.code==='EADDRINUSE')server.listen(0,host)
 else throw err
 })
 server.once('listening',()=>{
 const url='http://'+host+':'+server.address().port+'/'
 console.log('minute 3.1  '+url);if(wifi)console.log('Ava see aadress sama WiFi telefoni brauseris. Sulgemiseks Ctrl+C.')
 if(process.argv.includes('--open')&&process.platform==='win32')require('node:child_process').spawn('explorer.exe',[url],{windowsHide:true})
 })
 server.listen(3030,host)
}
module.exports={decode,urbanPaths,regionalPaths,known,replaceLines,convert,cityLines,regionLines,cityGPS,archive,parse,plan}

