-- Prove2me | solution 1 for DynApproxIdx.Main.native_fifo_service_source_returns
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-09T19:44:42.865814+00:00
-- url     : https://prove2.me/submissions/a9e6a7f8-7008-4bc4-acf9-0e126d71c8da

import Definitions.hex_19.hex_9f.Def_DynApproxIdx_Main_NativeBatchLane
import Theorems.hex_31.hex_96.Thm_DynApproxIdx_Main_native_fifo_matched_job_coins
import Theorems.hex_ec.hex_f6.Thm_DynApproxIdx_Main_native_fifo_source_job_progress
open DynBrooks DynApproxIdx.Main DynApproxIdx.Main.NativeFIFO DynApproxIdx.Main.NativeFIFO.ServiceImage DynApproxIdx.Main.NativeFIFO.ServiceBatch
set_option maxHeartbeats 1500000
private theorem selectMem {w : ℕ} (d : BankConfig w) (b i : ℕ) : i∈bankKeys d b ↔ d.cells (b,i) ≠ 0 := by
  constructor
  · intro hm
    obtain ⟨⟨j,a⟩,hmem,hkey⟩:=Finset.mem_image.mp hm
    obtain ⟨hcell,hb⟩:=Finset.mem_filter.mp hmem
    change j=b at hb
    change a=i at hkey
    subst j; subst a
    exact Finsupp.mem_support_iff.mp hcell
  · intro hm
    exact Finset.mem_image.mpr ⟨(b,i),Finset.mem_filter.mpr ⟨Finsupp.mem_support_iff.mpr hm,rfl⟩,rfl⟩

private theorem currentSpace {w : ℕ} (b : ℕ) (c d : BankConfig w) (s : Config w)
    (hc : ∀ i,d.cells (b,i)=s.mem i) (other : ∀ k ≠ b, ∀ i,d.cells (k,i)=c.cells (k,i)) :
    (d.cells.support.card : ℕ∞) = (otherBankCells c b : ℕ∞)+usedCells s := by
  have aux : ∀ (k : ℕ×ℕ), k.1 ≠ b → d.cells k=c.cells k := fun k h => other k.1 h k.2
  have same : d.cells.support.filter (fun k => k.1 ≠ b)=c.cells.support.filter (fun k => k.1 ≠ b) := by
    ext k
    by_cases h : k.1=b
    · simp [h]
    · simp [h,Finsupp.mem_support_iff,aux k h]
  have inj : Set.InjOn (Prod.snd : ℕ×ℕ → ℕ) (↑(d.cells.support.filter (fun k => k.1=b)) : Set (ℕ×ℕ)) := by
    intro x hx y hy he
    apply Prod.ext _ he
    exact (Finset.mem_filter.mp hx).2.trans (Finset.mem_filter.mp hy).2.symm
  have setEq : {i : ℕ | s.mem i ≠ 0}=(bankKeys d b : Set ℕ) := by
    ext i; simp only [Set.mem_ofPred_eq,Finset.mem_coe,selectMem,hc]
  have total:=Finset.card_filter_add_card_filter_not (s:=d.cells.support) (fun k => k.1=b)
  unfold otherBankCells usedCells
  rw [setEq,Set.encard_coe_eq_coe_finsetCard,bankKeys,Finset.card_image_of_injOn inj,←Nat.cast_add,←same]
  exact congrArg (fun z : ℕ => (z:ℕ∞)) (total.symm.trans (Nat.add_comm _ _))

private theorem runAdd {w : ℕ} (L : BankProgram) (ω : ℕ → BitVec w) (c : BankConfig w) (a b : ℕ) :
    bankRun L ω c (a+b)=bankRun L ω (bankRun L ω c a) b := by
  change (bankStep L ω)^[a+b] c=_
  rw [Nat.add_comm,Function.iterate_add_apply]
  rfl


private theorem blockedStep {w : ℕ} (L : BankProgram) (ω : ℕ→BitVec w) (c : BankConfig w)
    (h:BankCompleted L c) :bankStep L ω c=c := by
  obtain ⟨⟨i,cmd⟩,inp⟩:=h;simp [bankStep,step,cmd,inp,List.getElem?_map,BankInstr.coreOpcode]
private theorem bankFixed {w : ℕ} (L : BankProgram) (ω : ℕ→BitVec w) (c : BankConfig w)
    (h:bankStep L ω c=c) (n : ℕ) : bankRun L ω c n=c := by
  induction n with
  | zero=> rfl
  | succ n ih=> rw [runAdd,ih];exact h
private theorem noEarly {w : ℕ} (L : BankProgram) (ω : ℕ→BitVec w) (c : BankConfig w) (n : ℕ)
    (done:¬BankCompleted L (bankRun L ω c n)) : ∀j≤ n,¬BankCompleted L (bankRun L ω c j) := by
  intro j hj block
  obtain ⟨v,hv⟩:=Nat.exists_eq_add_of_le hj
  apply done;rw [hv,runAdd,bankFixed L ω _ (blockedStep _ _ _ block)];exact block

private theorem hostUntil {w : ℕ} (L : BankProgram) (ω : ℕ→BitVec w) (ops : List (List ℕ)) (last i : ℕ)
    (c : BankConfig w) (n : ℕ) (early : ∀ a<n,¬BankCompleted L (bankRun L ω c a)) :
    (hostTick L ops last ω)^[n] (⟨i,c⟩:HostCursor w)=⟨i,bankRun L ω c n⟩ := by
  induction n with
  | zero=>rfl
  | succ n ih=>
    rw [Function.iterate_succ_apply',ih (fun a ha=>early _ (by omega))]
    have openNow:=early n (by omega)
    simp only [hostTick,openNow,if_false]
    change (⟨i,bankStep L ω (bankRun L ω c n)⟩:HostCursor w)=⟨i,_⟩
    rw [show bankRun L ω c (n+1)=bankStep L ω (bankRun L ω c n) from Function.iterate_succ_apply' _ _ _]


private theorem hostMoves {w : ℕ} (L : BankProgram) (ops : List (List ℕ)) (last : ℕ) (ω : ℕ→BitVec w)
    (init : HostCursor w) (r i : ℕ) (c : BankConfig w) (start:(hostTick L ops last ω)^[r] init=⟨i,c⟩)
    (t : ℕ) (openNow:¬BankCompleted L (bankRun L ω c t)) :
    (hostTick L ops last ω)^[t+r] init=⟨i,bankRun L ω c t⟩:=by
  rw [Function.iterate_add_apply,start];exact hostUntil L ω ops last i c t (fun j hj=>noEarly L ω c t openNow j hj.le)

private theorem sumFeeds {w : ℕ} (R : Program) (η : ℕ→BitVec w) (start : Option (Config w)) (xs ys : List (List ℕ)) :
    stateFrom R η start (xs++ys)=stateFrom R η (stateFrom R η start xs) ys :=by
  induction xs generalizing start with
  | nil=>cases start <;>rfl
  | cons x xs ih=>cases start with
    | none=>cases ys <;>rfl
    | some c=>exact ih (complete R η (feed c x))
private theorem sourceSucc {w : ℕ} (R : Program) (η : ℕ→BitVec w) (inp : List ℕ) (ops : List (List ℕ)) (j : ℕ) (o : List ℕ)
    (hit:ops[j]?=some o) : stateAt R η inp ops (j+1)=(stateAt R η inp ops j).bind (fun c=>complete R η (feed c o)) :=by
  obtain ⟨bound,same⟩:=List.getElem?_eq_some_iff.mp hit
  unfold stateAt;rw [List.take_succ_eq_append_getElem bound,sumFeeds,same]
  cases stateFrom R η (complete R η (initConfig w inp)) (ops.take j) with
  | none=>rfl
  | some d=>simp only [Option.bind_some,stateFrom];cases complete R η (feed d o) <;>rfl
private theorem sourceFixed {w : ℕ} (R : Program) (η : ℕ→BitVec w) (s : Config w)
    (fixed : step R η s=s) (n : ℕ) : run R η s n=s := by
  induction n with
  | zero=>rfl
  | succ n ih=>change (step R η)^[n+1] s=s;rw [Function.iterate_succ_apply'];change step R η (run R η s n)=s;rw [ih,fixed]

private theorem failed {w : ℕ} (R : Program) (v : Config w) (nr : ¬jobRunning R v) (nb : ¬IsCompleted R v) :
    R[v.pc]?=none ∨ R[v.pc]?=some .halt := by
  cases h:R[v.pc]? with
  | none=>exact Or.inl rfl
  | some op=>
    cases op with
    | halt=>exact Or.inr rfl
    | read i=>
      have empty:v.input=[]:=by simpa [jobRunning,h] using nr
      exact (nb ⟨⟨i,h⟩,empty⟩).elim
    | _=>simp [jobRunning,h] at nr

private theorem sourceBefore {w : ℕ} (R : Program) (η : ℕ→BitVec w) (s : Config w) (n : ℕ)
    (finish : IsCompleted R (run R η s n)) (early : ∀ i < n,¬IsCompleted R (run R η s i)) :
    ∀ i < n,jobRunning R (run R η s i) := by
  intro i hi
  by_contra fail
  obtain ⟨r,hr⟩:=Nat.exists_eq_add_of_le hi.le
  have st:=failed R _ fail (early i hi)
  have fixed:step R η (run R η s i)=run R η s i := by
    rcases st with outside|halt
    · simp [step,outside]
    · simp [step,halt]
  have same:run R η s n=run R η s i := by
    rw [hr];change (step R η)^[i+r] s=_
    rw [Nat.add_comm i r,Function.iterate_add_apply]
    exact sourceFixed R η _ fixed r
  exact early i hi (same▸finish)


private theorem clockTime {w} (R : Program) (η : ℕ→BitVec w) (s : Config w)
    (bound : ℝ) (finite : LeReal (time R η s) bound) :
    ∃ N : ℕ,(N:ℝ)≤bound ∧ (N:ℕ∞)=time R η s ∧ complete R η s=some (run R η s N) ∧
        IsCompleted R (run R η s N) ∧ (∀i<N,¬IsCompleted R (run R η s i)) ∧ ∀i<N,jobRunning R (run R η s i) := by
  classical
  obtain ⟨m,hm,mb⟩:=finite
  by_cases hit : ∃n,IsCompleted R (run R η s n)
  · let N:=Nat.find hit
    have low : (N:ℕ∞)≤time R η s := by unfold time;refine le_iInf fun n=>le_iInf fun h=>?_ ;exact_mod_cast Nat.find_min' hit h
    have hi : time R η s≤(N:ℕ∞) := iInf_le_of_le N (iInf_le _ (Nat.find_spec hit))
    have equal:=le_antisymm low hi
    have em : N=m := by exact_mod_cast equal.trans hm
    have closed:=Nat.find_spec hit
    have early : ∀ i<N,¬IsCompleted R (run R η s i):= fun i hi=>Nat.find_min hit hi
    exact ⟨N,em ▸ mb,equal,dif_pos hit,closed,early,sourceBefore R η s N closed early⟩
  · have dead:∀i,¬IsCompleted R (run R η s i):=fun i h=>hit ⟨i,h⟩
    simp [time,dead] at hm

private theorem floorCells {u : ℕ∞} {T : ℝ} (h : LeReal u T) : u≤(⌊T⌋₊:ℕ) := by
  obtain ⟨m,rfl,hm⟩:=h
  exact_mod_cast Nat.le_floor hm

private theorem cleared {w} (f : (ℕ×ℕ) →₀ BitVec w) (a : ℕ) (key : ℕ×ℕ) :
    queueWrite f queueBank a default key=0 ∨ queueWrite f queueBank a default key=f key := by
  simp only [queueWrite,Finsupp.update_apply]
  split <;> first | exact Or.inl rfl | skip
  split <;> first | exact Or.inl rfl | skip
  split <;> first | exact Or.inl rfl | exact Or.inr rfl

private theorem dispatchFrame {w} {loc} {c d : BankConfig w} {bg : Fin 3} {q i limit s n h tail}
    (act : Dispatch loc c d bg q i limit s n h tail) :
    (∀ b,b∉([4,5,6]:List ℕ) → ∀a,d.cells (b,a)=c.cells (b,a)) ∧
    otherBankCells d bg.val≤otherBankCells c bg.val ∧
    ∀ r,r∉([16,17,18,20,21,24,25,64,68,69,70,98,109]:List ℕ) → d.cpu.mem r=c.cpu.mem r := by
  obtain ⟨_,cells,_,_,regs⟩:=act
  refine ⟨?_,?_,regs⟩
  · intro b allowed a;rw [cells];split
    · simp [queueWrite,queueBank,Finsupp.update_apply] at allowed ⊢;simp_all
    · rfl
  · apply Finset.card_le_card;intro key mem
    obtain ⟨nonzero,away⟩:=Finset.mem_filter.mp mem
    refine Finset.mem_filter.mpr ⟨Finsupp.mem_support_iff.mpr ?_,away⟩
    have hd:= Finsupp.mem_support_iff.mp nonzero
    rw [cells] at hd
    split at hd
    · rcases cleared c.cells h key with z|eq
      · exact False.elim (hd z)
      · rwa [eq] at hd
    · exact hd

theorem solution (core : StreamingJobStepSpec) (jobs : StreamingJobRunSpec) (linked : LinkedProgramSpec) (scan : OracleScanSpec)
    (R : Program) (cap slice k s : ℕ) (σ : List Op) (last op w : ℕ) (ω v : ℕ→BitVec w)
    (bg : Fin 3) (O : ℕ) (base : BankConfig w) (plan : List Op) (K V T : ℝ) :
    let L:=program R cap slice;let loc:=address R cap slice;let ask:=oracle R cap slice k σ last w;let init:=initialCursor w k
    let seen:=fun r=>(virtualLanes ask init v r).seen;let tick:=hostTick L (σ.map Op.words) last ω
    let reach:=fun c:BankConfig w=>∃r,tick^[r] init=⟨op,c⟩;let id:=(backgroundScript k σ op).tag;let η:=laneWords id v
    6<2^(w-1) → DemandMatches (pairedLaneDemand ask init) ω v → SourceJobTimes R η k s plan (K*s) V → SourceJobCells R η k s plan T →
    ServiceBatch.JobReturns L loc ω bg ((⌊V⌋₊+1)*(R.length+25)) (O+⌊T⌋₊) plan (ServiceBatch.Lane R η k s plan bg id O seen reach base) := by
  intro L loc ask init seen tick reach id η fit matched times mems prior c d o admitted inv p0 trip stage inp out coins pc edit header
  obtain ⟨q,i,lim,size,n,h,tail,act⟩:=stage
  obtain ⟨banks,space,regs⟩:=dispatchFrame act
  obtain ⟨x,atX,closedX,marked,data,count⟩:=inv.source
  obtain ⟨suffix,whole⟩:=admitted
  have item : plan[prior.length]?=some o := by rw [←whole,List.append_assoc];simp
  have wordItem : (plan.map Op.words)[prior.length]?=some o.words := by simp [List.getElem?_map,item]
  let start:=feed x o.words
  have beginAt : opStart R η [k,s] (plan.map Op.words) (prior.length+1)=some start := by simp [opStart,atX,wordItem,start]
  have bounded := times.2 prior.length o item edit
  rw [opTime,beginAt] at bounded
  obtain ⟨N,timeBound,exactTime,ended,closed,early,running⟩:=clockTime R η start V bounded
  have priorLe : prior.length+1≤plan.length := by have v:=congrArg List.length whole;simp at v;omega
  have okayMem (j : ℕ) (hj:j≤N) : usedCells (run R η start j)≤(⌊T⌋₊:ℕ) := by
    apply floorCells;apply mems _ priorLe _ beginAt j
    rw [←exactTime];exact_mod_cast hj
  have high:128 ≤ sourceMarks R bg:=by simp [sourceMarks]
  have markD : SourcePCMarks d (sourceMarks R bg) R.length start.pc:=by
    intro j hj;exact (regs _ (by simp;omega)).trans (marked j hj)
  have allowBg:bg.val∉([4,5,6]:List ℕ):=by simp;omega
  have dataD : ∀j,d.cells (bg.val,j)=start.mem j:=fun j=>(banks _ allowBg j).trans (data j)
  have one: d.cpu.mem Reg.one=1:=(regs _ (by decide)).trans inv.one
  have zero:d.cpu.mem Reg.zero=0:=(regs _ (by decide)).trans inv.zero
  have cnt:seen d.cpu.coinPos id=start.coinPos:=coins ▸ count
  have empty:d.cpu.input=[]:=inp.trans inv.input
  have raw:d.cpu.input.length+1<2^(w-1):=by rw [empty];change 1<_;omega
  have lk:= (linked R cap slice).2
  have openD:¬BankCompleted L d:=by
    have hd : L[loc (.jobImage bg)]?=some (.core (.sub 19 21 4)):=lk (.jobImage bg) 0 (by simp [block,JobLayout.code,JobLayout.pre])
    rintro ⟨⟨r,h⟩,_⟩;rw [pc,hd] at h;cases h
  have rd:reach d:=by
    obtain ⟨u,_,eq⟩:=trip;obtain ⟨b,hb⟩:=inv.reached
    exact ⟨u+b,eq ▸ hostMoves L _ last ω init b op c hb u (eq ▸ openD)⟩
  have route:=(native_fifo_matched_job_coins linked scan core R cap slice k σ last op 2 bg w ω v matched d start o.words rd
    (by omega) raw pc one zero markD (header x) dataD cnt).2 (by decide)
  obtain ⟨t,_,time,pout,emp,hidden,used,marks,newBank,frame,file,peak⟩:=
    (native_fifo_source_job_progress linked core jobs R cap slice bg false w ω η d start o.words (by omega) raw pc one zero markD (header x) dataD route.1).1 N closed early
  let e:=bankRun L ω d t
  let y:=run R η start N
  have seenY : seen e.cpu.coinPos id=y.coinPos ∧ ∀j≠id,seen e.cpu.coinPos j=seen d.cpu.coinPos j := by
    obtain ⟨u,_,_,_,_,_,_,_,pos,ct,rest⟩:=route.2 N running
    change e.cpu.coinPos=_ at used
    change (bankRun L ω d u).cpu.coinPos=d.cpu.coinPos+(y.coinPos-start.coinPos) at pos
    change e.cpu.coinPos=d.cpu.coinPos+(y.coinPos-start.coinPos) at used
    rw [used,←pos];exact ⟨ct,rest⟩
  have other:otherBankCells d bg.val≤O:=space.trans inv.others
  have finalCells : e.cells.support.card≤O+⌊T⌋₊ := by
    have sp := currentSpace bg.val d e y newBank frame
    have hy:=okayMem N le_rfl
    have both : (e.cells.support.card:ℕ∞)≤(O:ℕ∞)+(⌊T⌋₊:ℕ) := sp.le.trans (add_le_add (by exact_mod_cast other) hy)
    exact_mod_cast both
  have eOther:otherBankCells e bg.val=otherBankCells d bg.val := by
    unfold otherBankCells;congr 1;ext key;by_cases eq:key.1=bg.val
    · simp [eq]
    · simp [eq,Finsupp.mem_support_iff,show e.cells key=d.cells key from frame _ eq _]
  have eReach:reach e:=by obtain ⟨b,hb⟩:=rd;exact ⟨t+b,hostMoves L _ last ω init b op d hb t (peak t le_rfl).1⟩
  have oneE:e.cpu.mem Reg.one=d.cpu.mem Reg.one:=file _ (by decide) (by decide) (Or.inl (by change 4<_;omega))
  have zeroE:e.cpu.mem Reg.zero=d.cpu.mem Reg.zero:=file _ (by decide) (by decide) (Or.inl (by change 5<_;omega))
  have stable:Lane R η k s plan bg id O seen reach base (prior++[o]) e := by
    refine ⟨eReach,emp,oneE.trans one,zeroE.trans zero,eOther ▸ other,?_,?_,?_,?_⟩
    · intro b ne outside j;exact (frame b ne j).trans ((banks b outside j).trans (inv.banks b ne outside j))
    · intro r hr range skip zone
      exact (file r hr range zone).trans ((regs r (by simp at skip ⊢;omega)).trans (inv.regs r hr range skip zone))
    · intro j ne;rw [seenY.2 j ne,coins];exact inv.coins j ne
    · refine ⟨y,?_,closed,marks,newBank,seenY.1⟩
      simp only [List.length_append,List.length_cons,List.length_nil,Nat.zero_add,sourceSucc R η [k,s] _ _ _ wordItem,atX,Option.bind_some];exact ended
  have nCost : N≤⌊V⌋₊:=Nat.le_floor timeBound
  refine ⟨t,time.trans (Nat.mul_le_mul_right _ (by omega)),pout,stable,emp.trans empty.symm,?_,?_,oneE,zeroE,?_,finalCells,?_⟩
  · simpa using hidden
  · intro r lo hi;exact file _ (by omega) (Or.inr lo) (Or.inl (by omega))
  · intro b hb j;exact frame _ (by omega) j
  · intro j hj;obtain ⟨i,hi,hs⟩:=(peak j hj).2
    have both : ((bankRun L ω d j).cells.support.card:ℕ∞)≤(O:ℕ∞)+(⌊T⌋₊:ℕ)+1 :=
      hs.trans (add_le_add (add_le_add (show (otherBankCells d bg.val:ℕ∞)≤(O:ℕ∞) by exact_mod_cast other) (okayMem i hi)) le_rfl)
    have small : (bankRun L ω d j).cells.support.card≤O+⌊T⌋₊+1:=by exact_mod_cast both
    omega
