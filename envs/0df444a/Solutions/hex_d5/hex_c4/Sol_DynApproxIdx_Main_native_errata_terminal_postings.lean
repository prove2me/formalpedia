-- Prove2me | solution 1 for DynApproxIdx.Main.native_errata_terminal_postings
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-09T21:38:45.614502+00:00
-- url     : https://prove2.me/submissions/404c9715-5a2b-4a1c-9719-415c4543b4cf

import Definitions.hex_72.hex_a4.Def_DynApproxIdx_Main_AnchorTerminalPostings
import Theorems.hex_22.hex_ef.Thm_DynApproxIdx_Main_native_command_link
open DynBrooks DynApproxIdx.Main DynApproxIdx.Main.RangeTree DynApproxIdx.Main.RangeTree.RAM DynApproxIdx.Main.RangeTableArenas DynApproxIdx.Main.AnchorCartesianRows DynApproxIdx.Main.AnchorTerminalPostings
open RangeTree.RAM.Expr (reg)
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192
@[simp] private theorem sameHandle {a i j d:ℕ}:handle a i d=handle a j d ↔ i=j:=by unfold handle;omega
@[simp] private theorem countEq {b a c:ℕ}:countCell b a=countCell b c ↔ a=c:=by simp [countCell,cell,Nat.pair_eq_pair]
@[simp] private theorem axisEq {b a c i j:ℕ}:axis b a i=axis b c j ↔ a=c ∧ i=j:=by simp [axis,cell,Nat.pair_eq_pair]
@[simp] private theorem countNe {b a c j:ℕ}:countCell b a≠axis b c j:=by simp [countCell,axis,cell,Nat.pair_eq_pair];omega
@[simp] private theorem axisNe {b a c j:ℕ}:axis b c j≠countCell b a:=Ne.symm countNe
private theorem countHigh (b a:ℕ):128 ≤ countCell b a:=by unfold countCell cell;omega
private theorem axisHigh (b a i:ℕ):128 ≤ axis b a i:=by unfold axis cell;omega
private structure PushRegs (base orig side id val:ℕ) (s:NatState) : Prop where
  rb:s.mem 59=base
  ro:s.mem 49=orig
  rs:s.mem 40=side
  ri:s.mem 41=id
  rv:s.mem 42=val
private theorem pushRun {R b o side id val domain:ℕ} {p:ℕ→List ℕ} {s:NatState}
    (regs:PushRegs b o side id val s) (rep:prefixLists b o side domain s p) (inside:id<domain)
    (bnd:b<R) (org:o<R) (sid:side<R) (idx:id<R) (value:val<R) (tab:handle o id side<R) (cnt:(p id).length<R) (large:128<R):
    let t:=emitted b o side id val p s
    BEval R push s 4 t ∧ prefixLists b o side domain t (extended p id val) ∧
    ∀j,j≠43 → j≠44 → j≠countCell b (handle o id side) → j≠axis b (handle o id side) (p id).length → t.mem j=s.mem j:=by
  intro t
  let k:=handle o id side
  let n:=(p id).length
  let u:=s.put 44 k
  let v:=u.put 43 n
  let z:=v.put (axis b k n) val
  have stableU (j:ℕ) (ne:j≠44):u.mem j=s.mem j:=by simp [u,NatState.put,Function.update_of_ne ne]
  have stableV (j:ℕ) (a:j≠43) (c:j≠44):v.mem j=s.mem j:=by simp [v,u,NatState.put,Function.update_of_ne a,Function.update_of_ne c]
  have both (j:ℕ) (h:128 ≤ j):v.mem j=s.mem j:=stableV j (by omega) (by omega)
  have storeFrame (j:ℕ) (ne:j≠axis b k n):z.mem j=v.mem j:=by simp [z,NatState.put,Function.update_of_ne ne]
  have r44:u.mem 44=k:=by simp [u,NatState.put]
  have v44:v.mem 44=k:=by simp [v,u,NatState.put]
  have r43:v.mem 43=n:=by simp [v,NatState.put]
  have gv:=axisHigh b k n
  have setk:BEval R (.set 44 (reg 49+2*reg 41+reg 40)) s 1 u:=by
    have eq:(reg 49+2*reg 41+reg 40:Expr).eval s.mem=k:=by change s.mem 49+2*s.mem 41+s.mem 40=_;rw [regs.ro,regs.ri,regs.rs];rfl
    change BEval _ _ _ _ (s.put 44 k);rw [←eq];exact .set ⟨⟨⟨Or.inl (by decide),regs.ro ▸ org⟩,by change 2<R;omega,Or.inl (by decide),regs.ri ▸ idx⟩,Or.inl (by decide),regs.rs ▸ sid⟩
  have countAddress {a:NatState} (rb:a.mem 59=b) (rk:a.mem 44=k):
      countPtr.eval a.mem=countCell b k ∧ countPtr.small R a.mem:=by
    refine ⟨by simp [countPtr,physical,countCell,cell,Expr.eval,Op.nat,rb,rk],?_⟩
    exact ⟨⟨⟨Or.inl (by decide),rb ▸ bnd⟩,large⟩,⟨Or.inl (by decide),rk ▸ tab⟩,by change 127<R;omega⟩
  obtain ⟨cc,cs⟩:=countAddress ((stableU 59 (by decide)).trans regs.rb) r44
  have ch:=countHigh b k
  have data:u.mem (countPtr.eval u.mem)=n:=by rw [cc,stableU _ (by omega)];exact (rep id inside).1
  have setn:BEval R (.set 43 (.load countPtr)) u 1 v:=by
    change BEval _ _ _ _ (u.put 43 n);rw [←data];exact .set ⟨cs,Or.inr (cc ▸ ch),data ▸ cnt⟩
  have vb:v.mem 59=b:=(stableV 59 (by decide) (by decide)).trans regs.rb
  have out:entryPtr.eval v.mem=axis b k n:=by simp [entryPtr,physical,axis,cell,Expr.eval,Op.nat,vb,v44,r43]
  have small:entryPtr.small R v.mem:=⟨⟨⟨Or.inl (by decide),vb ▸ bnd⟩,large⟩,⟨Or.inl (by decide),v44 ▸ tab⟩,large,Or.inl (by decide),r43 ▸ cnt⟩
  have vv:v.mem 42=val:=(stableV 42 (by decide) (by decide)).trans regs.rv
  have wr:BEval R (.store entryPtr (reg 42)) v 1 z:=by
    change BEval _ _ _ _ (v.put (axis b k n) val);rw [←out,←vv];exact .store small (Or.inr (out ▸ gv)) ⟨Or.inl (by decide),vv ▸ value⟩
  obtain ⟨fc,fs⟩:=countAddress ((storeFrame 59 (by omega)).trans vb) ((storeFrame 44 (by omega)).trans v44)
  have z43:z.mem 43=n:=(storeFrame 43 (by omega)).trans r43
  have wc:BEval R (.store countPtr (reg 43+1)) z 1 t:=by
    change BEval _ _ _ _ (z.put (countCell b k) (n+1));rw [←fc,←z43];exact .store fs (Or.inr (fc ▸ ch)) ⟨⟨Or.inl (by decide),z43 ▸ cnt⟩,by change 1<R;omega⟩
  have all (j:ℕ) (a:j≠43) (c:j≠44) (e:j≠countCell b k) (f:j≠axis b k n):t.mem j=s.mem j:=by
    change (z.put (countCell b k) (n+1)).mem j=s.mem j
    simp only [NatState.put,Function.update_of_ne e];exact (storeFrame j f).trans (stableV j a c)
  refine ⟨.seq setk (.seq setn (.seq wr (.seq wc (.skip _)))),?_,all⟩
  intro i hi
  by_cases eq:i=id
  · subst i
    have put:(extended p id val) id=p id++[val]:=by simp [extended]
    rw [put]
    constructor
    · simp [t,emitted,NatState.put]
    · intro j hj
      by_cases was:j<(p id).length
      · rw [List.getElem_append_left was]
        have big:=axisHigh b k j
        exact (all (axis b k j) (by omega) (by omega) axisNe (by simp [n,show j≠(p id).length by omega])).trans ((rep id inside).2 j was)
      · have eq:j=n:=by simp at hj;dsimp [n];omega
        subst j
        simp [t,emitted,NatState.put,axisNe,n]
  · have ne:handle o i side≠k:=by simpa [k] using eq
    rw [show extended p id val i=p i by simp [extended,Function.update_of_ne eq]]
    constructor
    · have big:=countHigh b (handle o i side)
      exact (all _ (by omega) (by omega) (by simpa using ne) countNe).trans ((rep i hi).1)
    · intro j hj
      have big:=axisHigh b (handle o i side) j
      exact (all _ (by omega) (by omega) axisNe (by simp [ne])).trans ((rep i hi).2 j hj)
open IndexedErrata ErrataBuckets ErrataDivergence
private def keep (j:ℕ):=j≠41 ∧ j≠42 ∧ j≠43 ∧ j≠44
private structure State (base origin side input r stop:ℕ) (s:NatState) : Prop where
  rb:s.mem 59=base
  ro:s.mem 49=origin
  sideReg:s.mem 40=side
  inputReg:s.mem 38=input
  size:s.mem 39=stop
  cursor:s.mem 42=r
private theorem ingestTail {R b o side domain input:ℕ} (entries:List Entry) (r stop:ℕ) (p:ℕ→List ℕ) (s:NatState)
    (env:State b o side input r stop s) (rep:prefixLists b o side domain s p)
    (disk:∀j (hj:j<entries.length),s.mem (axis b input (r+j))=entries[j].1)
    (within:∀e∈entries,e.1<domain) (limits:∀i<domain,(p i).length ≤ r) (end_:r+entries.length=stop)
    (fits:stop<R ∧ b<R ∧ o<R ∧ side<R ∧ domain ≤ R ∧ input<R ∧ 128<R)
    (bounds:∀i<domain,handle o i side<R) (dis:∀i<domain,input≠handle o i side) :
    ∃t,BEval R (.whileLt (reg 42) (reg 39) ingestRow) s (7*entries.length+1) t ∧
      prefixLists b o side domain t (fun i=>p i++positions i r entries) ∧ State b o side input stop stop t ∧
      t.input=s.input ∧ t.output=s.output ∧ ∀j,keep j → outside b o side domain j → t.mem j=s.mem j:=by
  induction entries generalizing r s p with
  | nil=>
    have eq:r=stop:=by simpa using end_
    have test:(reg 42).small R s.mem ∧ (reg 39).small R s.mem:=⟨⟨Or.inl (by decide),env.cursor ▸ (eq ▸ fits.1)⟩,Or.inl (by decide),env.size ▸ fits.1⟩
    exact ⟨s,.stop test (by change s.mem 39 ≤ s.mem 42;rw [env.cursor,env.size,eq]),by simpa [positions] using rep,eq ▸ env,rfl,rfl,by simp⟩
  | cons e es ih=>
    have inside:=within e (by simp)
    have cap:=fits.1
    have rr:r+1 ≤ stop:=by simp at end_;omega
    let a:=s.put 41 e.1
    let z:=a.put 42 (r+1)
    let k:=handle o e.1 side
    let n:=(p e.1).length
    let v:=emitted b o side e.1 (r+1) p z
    have stableZ (j:ℕ) (ha:j≠41) (hb:j≠42):z.mem j=s.mem j:=by simp [z,a,NatState.put,Function.update_of_ne ha,Function.update_of_ne hb]
    have bigZ (j:ℕ) (h:128 ≤ j):z.mem j=s.mem j:=stableZ j (by omega) (by omega)
    have post:prefixLists b o side domain z p:=by
      intro i hi
      exact ⟨(bigZ _ (countHigh ..)).trans (rep i hi).1,fun j hj=>(bigZ _ (axisHigh ..)).trans ((rep i hi).2 j hj)⟩
    have rz:PushRegs b o side e.1 (r+1) z:=⟨(stableZ _ (by decide) (by decide)).trans env.rb,
      (stableZ _ (by decide) (by decide)).trans env.ro,(stableZ _ (by decide) (by decide)).trans env.sideReg,
      by simp [z,a,NatState.put],by simp [z,NatState.put]⟩
    have sb:=fits.2.1
    have so:=fits.2.2.1
    have ss:=fits.2.2.2.1
    have sd:=fits.2.2.2.2.1
    have si:=fits.2.2.2.2.2.1
    have large:=fits.2.2.2.2.2.2
    have count:=limits e.1 inside
    obtain ⟨push_,added,protect⟩:=pushRun (R:=R) rz post inside sb so ss (by omega) (by omega) (bounds _ inside) (by omega) large
    let ptr:=physical (reg 38) (128+reg 42)
    have loc:ptr.eval s.mem=axis b input r:=by simp [ptr,physical,axis,cell,Expr.eval,Op.nat,env.rb,env.inputReg,env.cursor]
    have data:s.mem (ptr.eval s.mem)=e.1:=by rw [loc];have h:=disk 0 (by simp);change s.mem (axis b input (r+0))=e.1 at h;exact h
    have sm:ptr.small R s.mem:=⟨⟨⟨Or.inl (by decide),env.rb ▸ sb⟩,large⟩,⟨Or.inl (by decide),env.inputReg ▸ si⟩,large,Or.inl (by decide),env.cursor ▸ (by omega)⟩
    have load:BEval R (.set 41 (.load ptr)) s 1 a:=by
      change BEval _ _ _ _ (s.put 41 e.1);rw [←data];exact .set ⟨sm,Or.inr (loc ▸ axisHigh ..),data ▸ (by omega)⟩
    have a42:a.mem 42=r:=by simpa [a,NatState.put] using env.cursor
    have inc:BEval R (incr 42) a 1 z:=by
      change BEval _ (.set 42 (reg 42+1)) _ _ (a.put 42 (r+1));rw [←a42]
      exact .set ⟨⟨Or.inl (by decide),a42 ▸ (by omega)⟩,by change 1<R;omega⟩
    have unwritten (j:ℕ) (hk:keep j) (out:outside b o side domain j):v.mem j=s.mem j:=
      (protect j hk.2.2.1 hk.2.2.2 (out _ inside).1 ((out _ inside).2 _)).trans (stableZ _ hk.1 hk.2.1)
    have low (j:ℕ) (h:j<64):outside b o side domain j:=by
      intro i _
      exact ⟨by have:=countHigh b (handle o i side);omega,fun a=>by have:=axisHigh b (handle o i side) a;omega⟩
    have c42:v.mem 42=r+1:=(protect 42 (by decide) (by decide) ((low 42 (by decide) _ inside).1) ((low 42 (by decide) _ inside).2 _)).trans rz.rv
    have vs:State b o side input (r+1) stop v:=⟨(unwritten _ (by unfold keep; decide : keep 59) (low _ (by decide))).trans env.rb,
      (unwritten _ (by unfold keep; decide : keep 49) (low _ (by decide))).trans env.ro,(unwritten _ (by unfold keep; decide : keep 40) (low _ (by decide))).trans env.sideReg,
      (unwritten _ (by unfold keep; decide : keep 38) (low _ (by decide))).trans env.inputReg,(unwritten _ (by unfold keep; decide : keep 39) (low _ (by decide))).trans env.size,c42⟩
    have disk' (j:ℕ) (hj:j<es.length):v.mem (axis b input (r+1+j))=es[j].1:=by
      have ge:=axisHigh b input (r+1+j)
      rw [unwritten _ (by unfold keep;omega)]
      · have h:=disk (j+1) (by simp;omega)
        change s.mem (axis b input (r+(j+1)))=es[j].1 at h
        simpa [Nat.add_assoc,Nat.add_comm 1 j] using h
      · intro i hi;exact ⟨axisNe,fun a=>by simp [dis _ hi]⟩
    have limits' (i:ℕ) (hi:i<domain):(extended p e.1 (r+1) i).length ≤ r+1:=by
      by_cases h:i=e.1
      · subst i;simp [extended];exact count
      · simpa [extended,Function.update_of_ne h] using (limits i hi).trans (Nat.le_succ r)
    obtain ⟨t,path,final_,last,inp,out,frame⟩:=ih (r+1) _ v vs added disk' (fun x hx=>within x (by simp [hx]))
      limits' (by simp at end_;omega)
    have finalRep:prefixLists b o side domain t (fun i=>p i++positions i r (e::es)):=by
      have eq:(fun i=>p i++positions i r (e::es))=(fun i=>extended p e.1 (r+1) i++positions i (r+1) es):=by
        funext i;by_cases h:e.1=i
        · subst i;simp [positions,extended]
        · simp [positions,extended,h,Function.update_of_ne (Ne.symm h)]
      rwa [eq]
    have test:(reg 42).small R s.mem ∧ (reg 39).small R s.mem:=⟨⟨Or.inl (by decide),env.cursor ▸ (by omega)⟩,Or.inl (by decide),env.size ▸ cap⟩
    have step:BEval R ingestRow s 6 v:=.seq load (.seq inc (.seq push_ (.skip _)))
    have tr:=Executes.more test (by change s.mem 42<s.mem 39;rw [env.cursor,env.size];omega) step path
    refine ⟨t,by rw [show 7*(e::es).length+1=1+6+(7*es.length+1) by simp;omega];exact tr,finalRep,last,inp,out,fun j a b=>(frame _ a b).trans (unwritten _ a b)⟩
theorem solution (entries:List Entry) (base origin side domain input σ:ℕ) (s:NatState)
    (start:prefixLists base origin side domain s (fun _=>[]))
    (disk:catalog s base input (entries.map Prod.fst)) (within:∀e∈entries,e.1<domain)
    (rb:s.mem 59=base) (ro:s.mem 49=origin) (rs:s.mem 40=side) (ri:s.mem 38=input) (size:s.mem 39=entries.length)
    (stop:entries.length<cap σ) (bb:base<cap σ) (bo:origin<cap σ) (bs:side<cap σ) (bd:domain ≤ cap σ) (bi:input<cap σ)
    (tabs:∀i<domain,handle origin i side<cap σ) (dis:∀i<domain,input≠handle origin i side) :
    ∃v,BEval (cap σ) ingest s (7*entries.length+2) v ∧
      prefixLists base origin side domain v (fun i=>positions i 0 entries) ∧ v.mem 42=entries.length ∧
      v.input=s.input ∧ v.output=s.output ∧ (∀j,j≠41 → j≠42 → j≠43 → j≠44 →
        AnchorTerminalPostings.outside base origin side domain j → v.mem j=s.mem j) ∧
      ∀ (w pc:ℕ) (st:Config w) (P:Program) (ω:ℕ→BitVec w),
        (8*(ingest.degree+1))*Nat.clog 2 (σ+3) ≤ w → st.pc=pc → At P pc (ingest.emit.code pc) →
        Matches s (view st) → ∃ j,j ≤ (ingest.emit.size+2)*(7*entries.length+2) ∧ (run P ω st j).pc=pc+ingest.emit.size ∧
          Matches v (view (run P ω st j)) ∧ (∀i<j,¬IsCompleted P (run P ω st i)) ∧
          ∀i ≤ j,(run P ω st i).coinPos=st.coinPos ∧ usedCells (run P ω st i) ≤ usedCells st+i := by
  let z:=s.put 42 0
  have large:128<cap σ:=by unfold cap;have le:=Nat.pow_le_pow_left (by omega : 3 ≤ σ+3) 8;omega
  have save (j:ℕ) (ne:j≠42):z.mem j=s.mem j:=by simp [z,NatState.put,Function.update_of_ne ne]
  have env:State base origin side input 0 entries.length z:=⟨(save _ (by decide)).trans rb,(save _ (by decide)).trans ro,
    (save _ (by decide)).trans rs,(save _ (by decide)).trans ri,(save _ (by decide)).trans size,by simp [z,NatState.put]⟩
  have rep:prefixLists base origin side domain z (fun _=>[]) :=by
    intro i hi;exact ⟨(save _ (by have:=countHigh base (handle origin i side);omega)).trans (start i hi).1,by simp⟩
  have src (j:ℕ) (h:j<entries.length):z.mem (axis base input (0+j))=entries[j].1:=by
    simp only [Nat.zero_add];rw [save _ (by have:=axisHigh base input j;omega)]
    have hj:j<(entries.map Prod.fst).length:=by simpa using h
    exact (disk j hj).trans (List.getElem_map (f:=Prod.fst) (l:=entries) (i:=j) (h:=hj))
  obtain ⟨v,path,filled,last,inp,out,frame⟩:=ingestTail entries 0 entries.length (fun _=>[]) z env rep src within
      (by simp) (by simp) ⟨stop,bb,bo,bs,bd,bi,large⟩ tabs dis
  have trace:BEval (cap σ) ingest s (7*entries.length+2) v:=by
    rw [show 7*entries.length+2=1+(7*entries.length+1) by omega]
    exact .seq (.set (by change 0<cap σ;omega)) path
  refine ⟨v,trace,by simpa only [List.nil_append] using filled,last.cursor,inp,out,fun j a b c d h=>(frame _ ⟨a,b,c,d⟩ h).trans (save _ b),?_⟩
  intro w pc st P ω wide entry code start
  have room:ingest.room:=by repeat' first | apply And.intro | exact True.intro | decide
  obtain ⟨j,time,pc',state,inside,peak⟩:=native_command_link _ room σ w wide s v _ trace P ω pc st entry code start
  exact ⟨j,time,pc',state,fun i hi=>(inside i hi).2.2,peak⟩
