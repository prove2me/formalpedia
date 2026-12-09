-- Prove2me | solution 1 for DynApproxIdx.Main.native_fifo_regular_operation_bounds
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-09T20:39:47.168612+00:00
-- url     : https://prove2.me/submissions/e5868a10-8f2c-4f47-a66b-273a334f1f70

import Theorems.hex_05.hex_18.Thm_DynApproxIdx_Main_native_fifo_charged_operation_to_service
import Theorems.hex_d6.hex_60.Thm_DynApproxIdx_Main_native_fifo_reaches_replay_service
import Theorems.hex_d3.hex_9e.Thm_DynApproxIdx_Main_native_fifo_finishes_serviced_boundary
import Theorems.hex_61.hex_70.Thm_DynApproxIdx_Main_native_fifo_boots_physical_phase_boundary
import Theorems.hex_f5.hex_a6.Thm_DynApproxIdx_Main_native_fifo_lane_boot
import Theorems.hex_3e.hex_bf.Thm_DynApproxIdx_Main_native_fifo_boot_resident_charge
import Theorems.hex_e3.hex_1c.Thm_DynApproxIdx_Main_native_fifo_charged_service_to_next_input
import Theorems.hex_b6.hex_09.Thm_DynApproxIdx_Main_native_fifo_regular_round_instruction_sum
import Theorems.hex_ee.hex_98.Thm_DynApproxIdx_Main_native_fifo_completed_trace_accounting
import Theorems.hex_2e.hex_c5.Thm_DynApproxIdx_Main_native_fifo_host_input_timeline
import Theorems.hex_c4.hex_d3.Thm_DynApproxIdx_Main_native_fifo_intercoin_trace
import Theorems.hex_45.hex_b7.Thm_DynApproxIdx_Main_bank_streaming_replay_ingress
import Theorems.hex_5b.hex_fb.Thm_DynApproxIdx_Main_bank_phase_clock
import Theorems.hex_45.hex_12.Thm_DynApproxIdx_Main_canonical_replay_scripts
import Theorems.hex_0e.hex_fc.Thm_DynApproxIdx_Main_online_fifo_controller
import Theorems.hex_5c.hex_7b.Thm_DynApproxIdx_Main_phase_history_bounds
import Theorems.hex_90.hex_20.Thm_DynBrooks_bank_streaming_source_job
import Theorems.hex_e2.hex_bf.Thm_DynBrooks_banked_source_coroutine
import Theorems.hex_c2.hex_e2.Thm_DynBrooks_banked_source_instruction_step
import Theorems.hex_2f.hex_f8.Thm_DynBrooks_banked_source_data_correct
import Theorems.hex_d0.hex_a6.Thm_DynBrooks_relocate_banked_registers
open DynBrooks DynApproxIdx.Main DynApproxIdx.Main.NativeFIFO
set_option maxHeartbeats 2000000
set_option maxRecDepth 8192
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
  | zero=>rfl
  | succ n ih=> rw [runAdd,ih];exact h
private theorem noEarly {w : ℕ} (L : BankProgram) (ω : ℕ→BitVec w) (c : BankConfig w) (n : ℕ)
    (done:¬BankCompleted L (bankRun L ω c n)) : ∀j≤n,¬BankCompleted L (bankRun L ω c j) := by
  intro j hj block
  obtain ⟨v,hv⟩:=Nat.exists_eq_add_of_le hj
  apply done;rw [hv,runAdd,bankFixed L ω _ (blockedStep _ _ _ block)];exact block

private theorem firstComplete {w : ℕ} (L : BankProgram) (ω : ℕ→BitVec w) (c d : BankConfig w) :
    bankComplete L ω c=some d ↔ ∃ n, d=bankRun L ω c n ∧ BankCompleted L d ∧ ∀ i<n,¬BankCompleted L (bankRun L ω c i) := by
  classical
  by_cases existsN:∃n,BankCompleted L (bankRun L ω c n)
  · rw [bankComplete,dif_pos existsN,Option.some.injEq]
    constructor
    · intro hd;subst d;exact ⟨_,rfl,Nat.find_spec existsN,fun _ h=>Nat.find_min existsN h⟩
    · rintro ⟨n,hd,done,no⟩
      have hn:Nat.find existsN=n:=by
        have a:=Nat.find_min' existsN (hd▸done)
        have b:¬Nat.find existsN<n:=fun h=>no _ h (Nat.find_spec existsN)
        omega
      rw [hn,hd]
  · rw [bankComplete,dif_neg existsN]
    constructor
    · intro h;cases h
    · rintro ⟨n,h,done,_⟩;exact (existsN ⟨n,h▸done⟩).elim


private theorem feedsAppend {w : ℕ} (L : BankProgram) (ω : ℕ→BitVec w) (start : Option (BankConfig w))
    (xs ys : List (List ℕ)) :
    bankStateFrom L ω start (xs++ys)=bankStateFrom L ω (bankStateFrom L ω start xs) ys := by
  induction xs generalizing start with
  | nil=>cases start <;>rfl
  | cons x xs ih=>cases start with
    | none=>cases ys <;>rfl
    | some c=>exact ih (bankComplete L ω (bankFeed c x))

private noncomputable def boundaryState {w : ℕ} (L : BankProgram) (ω : ℕ→BitVec w) (k : ℕ) (σ : List Op) (i : ℕ) :=
  bankStateFrom L ω (bankComplete L ω (bankInit w [k])) ((σ.map Op.words).take i)
private theorem stateZero {w : ℕ} (L : BankProgram) (ω : ℕ→BitVec w) (k : ℕ) (σ : List Op) :
    boundaryState L ω k σ 0=bankComplete L ω (bankInit w [k]) :=by
  unfold boundaryState;simp only [List.take_zero];cases bankComplete L ω (bankInit w [k]) <;>rfl
private theorem stateSucc {w : ℕ} (L : BankProgram) (ω : ℕ→BitVec w) (k : ℕ) (σ : List Op) (i : ℕ) (o : Op) (ho:σ[i]?=some o) :
    boundaryState L ω k σ (i+1)=(boundaryState L ω k σ i).bind (fun c=>bankComplete L ω (bankFeed c o.words)) :=by
  have atOp:(σ.map Op.words)[i]?=some o.words:=by simp [List.getElem?_map,ho]
  have inRange:i < (σ.map Op.words).length:=(List.getElem?_eq_some_iff.mp atOp).choose
  have same:(σ.map Op.words)[i]=o.words:=(List.getElem?_eq_some_iff.mp atOp).choose_spec
  unfold boundaryState;rw [List.take_succ_eq_append_getElem inRange,feedsAppend,same]
  cases bankStateFrom L ω (bankComplete L ω (bankInit w [k])) ((σ.map Op.words).take i) with
  | none=>rfl
  | some d=>simp only [Option.bind_some,bankStateFrom];cases bankComplete L ω (bankFeed d o.words) <;>rfl

private theorem beforeFrom {w : ℕ} (L : BankProgram) (ω : ℕ→BitVec w) (c : BankConfig w) (t : ℕ)
    (openNow:∀ j ≤ t,¬BankCompleted L (bankRun L ω c j)) (read:∃j,BankCompleted L (bankRun L ω c j)):
    ∃a,BankCompleted L (bankRun L ω (bankRun L ω c t) a):=by
  obtain ⟨j,h⟩:=read
  have large:t ≤ j:=by by_contra opposite;exact openNow j (by omega) h
  obtain ⟨a,rfl⟩:=Nat.exists_eq_add_of_le large
  exact ⟨a,(runAdd L ω c t a) ▸ h⟩
private theorem finishFrom {w : ℕ} (L : BankProgram) (ω : ℕ→BitVec w) (c d : BankConfig w) (t : ℕ)
    (early:∀j ≤ t,¬BankCompleted L (bankRun L ω c j)) (h:bankComplete L ω (bankRun L ω c t)=some d):
    bankComplete L ω c=some d:=by
  obtain ⟨a,atD,closed,after⟩:=(firstComplete L ω _ _).1 h
  apply (firstComplete L ω _ _).2
  refine ⟨t+a,atD.trans (runAdd L ω c t a).symm,closed,?_⟩
  intro j hj;by_cases before:j ≤ t
  · exact early j before
  · obtain ⟨b,rfl⟩:=Nat.exists_eq_add_of_le (by omega : t ≤ j)
    rw [runAdd];exact after b (by omega)

private theorem growTwo (n : ℕ) : n+1 ≤ 2^n:=by
  induction n with
  | zero=>decide
  | succ n ih=>rw [pow_succ];omega
private theorem roundRoom (cap slice k w : ℕ) (σ : List Op) (wide:(64+cap+slice)*widthReq k σ ≤ w) :
    12*widthReq k σ ≤ w ∧ 11 ≤ w ∧
    262144*(maxLen k σ+maxWord σ+1)+cap+slice+200 < 2^(w-5) ∧
    2^(w-1)=16*(2^(w-5)) ∧ 2^w=32*(2^(w-5)) :=by
  let u:=widthReq k σ
  have fit : maxLen k σ+maxWord σ+3 ≤ 2^u:=Nat.le_pow_clog (by decide : 1<2) _
  have un:2 ≤ u:=by by_contra nf;interval_cases u <;>norm_num at fit <;>omega
  have cheap:=Nat.mul_le_mul_right u (show 12 ≤ 64+cap+slice by omega)
  have ug:=Nat.mul_le_mul_right u (show 32 ≤ 64+cap+slice by omega)
  have cg:=Nat.mul_le_mul_left (64+cap+slice) (show 1 ≤ u by omega)
  change (64+cap+slice)*u ≤ w at wide
  have field:2^(u+20) ≤ 2^(w-6):=Nat.pow_le_pow_right (by decide) (by omega)
  have counter:2^(cap+slice+10) ≤ 2^(w-6):=Nat.pow_le_pow_right (by decide) (by simp only [Nat.mul_one] at cg;omega)
  have multiplier:=growTwo (cap+slice)
  rw [pow_add] at field counter;norm_num at field counter
  have step:2^(w-5)=2*(2^(w-6)):=by rw [show w-5=w-6+1 by omega,pow_succ,Nat.mul_comm]
  refine ⟨le_trans cheap wide,by omega,by omega,?_,?_⟩
  · rw [show w-1=(w-5)+4 by omega,pow_add];omega
  · calc 2^w=2^((w-5)+5):=by congr 1;omega
         _=32*2^(w-5):=by rw [pow_add];simp [Nat.mul_comm]
private theorem queueGrowth (k cap:ℕ) (σ:List Op) (i:ℕ) :
    let p:=(onlineReplay k cap σ i).1
    p.queue.edits.length≤p.age ∧ p.logRev.length≤p.age :=by
  let good:=fun (v:ReplayController×ReplayGhost)=>v.1.queue.edits.length≤v.1.age ∧ v.1.logRev.length≤v.1.age
  have step (v:ReplayController×ReplayGhost) (hv:good v) (o:Op):good (replayTransition k cap v o):=by
    obtain ⟨q,h⟩:=hv
    have ln:(releasedEdit (some o)).length≤1:=by cases o <;> simp [releasedEdit]
    change (v.1.advance k cap o).queue.edits.length≤(v.1.advance k cap o).age ∧ (v.1.advance k cap o).logRev.length≤(v.1.advance k cap o).age
    unfold ReplayController.advance;split
    · simp
    · simp only [DeferredQueue.next,List.length_drop,List.length_append];omega
  have all (xs:List Op) (v:ReplayController×ReplayGhost) (hv:good v):good (xs.foldl (replayTransition k cap) v):=by
    induction xs generalizing v with
    | nil=>exact hv
    | cons o os ih=>exact ih _ (step v hv o)
  exact all (σ.take i) (replayInitial k) ⟨le_rfl,le_rfl⟩
private theorem finiteCosts {w} (R : Program) (η : ℕ→BitVec w) (k s : ℕ) (τ : List Op)
    (allFin:∀i≤τ.length,opTime R η [k,s] (τ.map Op.words) i≠⊤) :
    ∃ B:ℕ,SourceJobTimes R η k s τ B B := by
  let f:=fun j=>(opTime R η [k,s] (τ.map Op.words) j).toNat
  let B:=(Finset.range (τ.length+1)).sup f
  have bound (j : ℕ) (hj:j≤τ.length) : LeReal (opTime R η [k,s] (τ.map Op.words) j) B := by
    refine ⟨f j,(ENat.natCast_toNat (allFin j hj)).symm,?_⟩
    exact_mod_cast (Finset.le_sup (f:=f) (Finset.mem_range.mpr (by omega : j<τ.length+1)))
  exact ⟨B,bound 0 (Nat.zero_le _),fun i o hit _=>bound (i+1) (List.getElem?_eq_some_iff.mp hit).1⟩
private theorem nonnegative {w} {R : Program} {η : ℕ→BitVec w} {k s : ℕ} {τ : List Op} {T:ℝ}
    (mem : SourceJobCells R η k s τ T) : 0≤T := by
  obtain ⟨m,_,bound⟩:=mem 0 (Nat.zero_le _) _ rfl 0 (by simp)
  exact (by positivity : 0≤(m:ℝ)).trans bound

private theorem stagesClose {w} (L:BankProgram) (ω:ℕ→BitVec w) (c:BankConfig w) (t:ℕ)
    (openNow:¬BankCompleted L (bankRun L ω c t)) : ∀u≤t,¬BankCompleted L (bankRun L ω c u):=by
  intro u hu blocked;obtain ⟨v,rfl⟩:=Nat.exists_eq_add_of_le hu
  rw [runAdd,bankFixed L ω _ (blockedStep _ _ _ blocked)] at openNow;exact openNow blocked
private theorem hostUntil {w} (L:BankProgram) (ω:ℕ→BitVec w) (ops:List (List ℕ)) (last i:ℕ) (c:BankConfig w) (n:ℕ)
    (early:∀j<n,¬BankCompleted L (bankRun L ω c j)) : (hostTick L ops last ω)^[n] (⟨i,c⟩:HostCursor w)=⟨i,bankRun L ω c n⟩:=by
  induction n with
  | zero=>rfl
  | succ n ih=>
    rw [Function.iterate_succ_apply',ih (fun j hj=>early _ (by omega))]
    change hostTick L ops last ω ⟨i,bankRun L ω c n⟩=_
    simp only [hostTick,early n (by omega),if_false]
    rw [show bankRun L ω c (n+1)=bankStep L ω (bankRun L ω c n) from Function.iterate_succ_apply' _ _ _]
private theorem fullPrefix {w} (cost:ℝ) (e:ℕ) (K:ℝ) (R:Program) (cap slice k d:ℕ) (σ:List Op) (last:ℕ) (ω v:ℕ→BitVec w)
    (lt:last≤σ.length) (good:lanesFinish R k d w v) (boot:LaneBoot R cap slice k d σ last ω v)
    (strong:∀x,bankComplete (program R cap slice) ω (bankInit w [k])=some x → PhysicalBoundary cost e K R cap slice k σ last 0 ω v x)
    (front:ToService cost e K R cap slice k d σ last ω v) (tail:FromService cost e K R cap slice k d σ last ω v)
    (i:ℕ) (hi:i≤last) :
    ∃ x,boundaryState (program R cap slice) ω k σ i=some x ∧ PhysicalBoundary cost e K R cap slice k σ last i ω v x:=by
  induction i with
  | zero=>obtain ⟨p,hp⟩:=boot.2 good;exact ⟨p,(stateZero ..).trans hp,strong p hp⟩
  | succ i ih=>
    obtain ⟨p,hp,rep⟩:=ih (by omega)
    have h:i<σ.length:=by omega
    let o:=σ[i];have got:σ[i]?=some o:=List.getElem?_eq_getElem h
    obtain ⟨n,openN,atMid⟩:=front i (by omega) p hp rep o got (Or.inl good)
    obtain ⟨z,done,state⟩:=tail i (by omega) p hp rep o got n openN atMid (Or.inl good)
    exact ⟨z,by rw [stateSucc _ _ _ _ i o got,hp,Option.bind_some];exact finishFrom _ _ _ _ _ openN done,state⟩
private theorem inclusive (cost:ℝ) (e cap:ℕ) (hc:1<cost) (flush:Flushes cap) (linked:LinkedProgramSpec) (scan:OracleScanSpec)
    (core:StreamingJobStepSpec) (jobs:StreamingJobRunSpec) (ingress:ReplayIngressSpec) (clk:PhaseClockSpec)
    (queue:QueueBankKernelSpec) (frozen:FrozenSnapshotSpec) (retire:RetirementBankSpec) (rel:BankRegLinkSpec)
    (K:ℝ) (d:ℕ) (R:Program) (hk:0<K) (limit:SourceLimit cost e K d R) :
    ∃ (C:ℝ) (cw:ℕ),0≤C ∧ ∀ k:ℕ,1≤k → ∀σ:List Op,ValidSeq σ → ∀w,cw*widthReq k σ≤w →
    ∀i:ℕ,i<σ.length → let j:=i+1;let slice:=initialSteps K
    CurrentCopies k σ d w j → ∀ω v,DemandMatches (demand R cap slice k σ j w) ω v → lanesFinish R k d w v →
    let L:=program R cap slice;let A:=liveScript k σ j;let B:=backgroundScript k σ j
    let s:=prefixSize k σ A.start;let t:=prefixSize k σ B.start;let b:=retiringScale k σ B.start
    let m:=retiredCells L ω k σ B.start;let q:=phaseLength t;let r:=i-B.start
    let α:=laneWords A.tag v;let β:=laneWords B.tag v;let n:=nAt k σ j;let old:=m-sweptSlots m q r
    (m:ℝ)≤K*b*scaleWork cost e k b ∧ ∃ st,bankStart L ω [k] (σ.map Op.words) j=some st ∧
     ∀ I U J V Q S T:ℝ,0≤U → 0≤V → 0≤Q → SourceJobTimes R α k s A.history I U →
      SourceJobTimes R β k t B.history (J*t) V →
      (∀ κ pat,σ[i]?=some (.qry κ pat) → LeReal (opTime R α [k,s] (A.history.map Op.words) A.history.length) (U+Q)) →
      SourceJobCells R α k s A.history S → SourceJobCells R β k t B.history T →
      ∃ steps,BankCompleted L (bankRun L ω st steps) ∧ (∀a<steps,¬BankCompleted L (bankRun L ω st a)) ∧
        (LeReal (time R β (initConfig w [k,t])) (K*t) → (steps:ℝ)≤C*(1+(Nat.clog 2 n:ℝ)+(U+V)+Q+((sweptSlots m q (r+1)-sweptSlots m q r:ℕ):ℝ))) ∧
        ∀a≤ steps,((bankRun L ω st a).cells.support.card:ℝ)≤610*(1+(n:ℝ))+S+T+(old:ℝ) :=by
  obtain ⟨cb,base⟩:=native_fifo_lane_boot cost e cap linked scan core K d R hk limit
  obtain ⟨cf,front⟩:=native_fifo_reaches_replay_service cost e cap hc flush linked scan core ingress frozen K d R hk limit
  obtain ⟨ct,tail⟩:=native_fifo_finishes_serviced_boundary cost e cap hc flush linked scan core clk queue frozen retire K d R hk limit
  obtain ⟨cr,metered⟩:=native_fifo_charged_operation_to_service cost e cap hc flush linked scan core ingress frozen K d R hk limit
  obtain ⟨C,cpos,price⟩:=native_fifo_regular_round_instruction_sum R cap (initialSteps K)
  let W:=64+cap+initialSteps K+cb+cf+ct+cr
  refine ⟨C,W,cpos,?_⟩
  intro k hk1 σ valid w fit i hi j slice copies ω v paired good L A B s t b m q r α β n old
  have tight (z:ℕ) (zle:z≤W): z*widthReq k σ≤w:=(Nat.mul_le_mul_right _ zle).trans fit
  have room:=roundRoom cap slice k w σ (tight _ (by dsimp only [W,slice];omega))
  have width:cap+2*maxLen k σ+20<2^(w-1):=by omega
  have b0:=base k hk1 σ valid w (tight _ (by dsimp only [W];omega)) j hi copies ω v paired
  have ff:=front k hk1 σ valid w (tight _ (by dsimp only [W];omega)) j hi ω v paired
  have tt:=tail k hk1 σ valid w (tight _ (by dsimp only [W];omega)) j hi ω v paired
  have mm:=metered k hk1 σ valid w (tight _ (by dsimp only [W];omega)) j hi ω v paired
  obtain ⟨prev,fromPrev,rep⟩:=fullPrefix cost e K R cap slice k d σ j ω v hi good b0
    (native_fifo_boots_physical_phase_boundary cost e K hc hk frozen linked scan core R cap slice k hk1 σ j w ω v paired room.1) ff tt i (by dsimp [j];omega)
  let o:=σ[i];have selected:σ[i]?=some o:=List.getElem?_eq_getElem hi
  let st:=bankFeed prev o.words
  have fetch:(σ.map Op.words)[i]?=some o.words:=by simp [List.getElem?_map,selected]
  have atSt:bankStart L ω [k] (σ.map Op.words) j=some st:=by
    change (match boundaryState L ω k σ i,(σ.map Op.words)[i]? with | some u,some xs=>some (bankFeed u xs) | _,_=>none)=_;rw [fromPrev,fetch]
  have represented:=rep
  obtain ⟨_,_,_,_,_,_,_,_,_,mFit,retired,_⟩:=rep
  refine ⟨retired,st,atSt,?_⟩
  intro I U J V Q S T up vp qp aTime bTime query aMem bMem
  let ctl:=(onlineReplay k cap σ i).1
  have info:=(online_fifo_controller k cap σ (flush k hk1 σ valid) i hi.le).1
  have scale:ctl.baseSize=t:=info.baseSize
  have age:ctl.age=r:=info.age
  have boundT:=phase_history_bounds k hk1 σ B.history B.start B.pivot i copies.2.schedule copies.2.activeFrom copies.2.activeUntil
  have baseLim:t≤2*n:=boundT.2.2.2
  have nlow:1≤n:=(Nat.one_le_two_pow (n:=k)).trans (le_max_right ..)
  have sizeNow:ctl.textLength≤n:=info.textLength ▸ le_max_left ..
  let logs:=(ctl.logRev.reverse++releasedEdit (some o)).length
  let sz:=max (TextScan.nextLength ctl.textLength o) (2^k)
  have xplus:TextScan.nextLength ctl.textLength o≤ctl.textLength+1:=by cases o <;>simp [TextScan.nextLength] <;>split <;>omega
  have nmin:2^k≤n:=le_max_right ..
  have nextLim:sz≤2*n:=by dsimp only [sz];omega
  have ar:(releasedEdit (some o)).length≤1:=by cases o <;>simp [releasedEdit]
  have lenLog:ctl.logRev.length≤ctl.age:=(queueGrowth k cap σ i).2
  have before:ctl.age<phaseLength ctl.baseSize:=by rw [info.age,info.baseSize];exact info.beforeEnd
  have logLim:logs≤2*n:=by dsimp only [logs];rw [List.length_append,List.length_reverse];simp only [phaseLength] at before;omega
  obtain ⟨a,g,work,ini,atMid,liveC,grantC,workC,initC,peak1⟩:=
    mm i rfl prev fromPrev represented o selected good I U Q S T qp aTime
      (fun κ pat h=>query κ pat (selected.trans (congrArg some h))) aMem bMem
  let first:=a+g+work+ini;let mid:=bankRun L ω st first
  have atStart:∃t,(hostTick L (σ.map Op.words) j ω)^[t] (initialCursor w k)=⟨j,st⟩:=
    (native_fifo_host_input_timeline L ω [k] (σ.map Op.words) j (by simp [j];omega)).2.1 j le_rfl st atSt
  have here:∃t,(hostTick L (σ.map Op.words) j ω)^[t] (initialCursor w k)=⟨j,mid⟩:=by
    obtain ⟨r,rr⟩:=atStart
    refine ⟨first+r,?_⟩;rw [Function.iterate_add_apply,rr];exact hostUntil L ω _ j j st first (fun t ht=>(peak1 t ht.le).1)
  obtain ⟨bg,sw,rot,bgc,sc,rc,xpc,hdr,erased,freed,endPC,_,done,_,_,peak2,_,_⟩:=
    native_fifo_charged_service_to_next_input core jobs linked scan rel retire clk R cap slice k flush hk1 σ valid j i o selected width ω v st mid first J V S T paired atSt rfl here atMid mFit bTime bMem aMem
  let all:=first+(bg+sw+rot)
  have endEq:bankRun L ω st all=bankRun L ω mid (bg+sw+rot):=runAdd L ω st first _
  have ok:BankCompleted L (bankRun L ω st all):=endEq ▸ done
  classical
  have hit:∃n,BankCompleted L (bankRun L ω st n):=⟨all,ok⟩
  let steps:=Nat.find hit
  have firstDone:BankCompleted L (bankRun L ω st steps):=Nat.find_spec hit
  have early:∀u<steps,¬BankCompleted L (bankRun L ω st u):=fun _ h=>Nat.find_min hit h
  have shorter:steps≤all:=Nat.find_min' hit ok
  refine ⟨steps,firstDone,early,?_,?_⟩
  · intro funded
    have reclaimed:sweptSlots m (phaseLength ctl.baseSize) (ctl.age+1)-sweptSlots m (phaseLength ctl.baseSize) ctl.age=sweptSlots m q (r+1)-sweptSlots m q r:=by rw [age,scale]
    have swC:sw≤6*(sweptSlots m q (r+1)-sweptSlots m q r)+33:=reclaimed ▸ sc
    have block:BankCompleted L (bankRun L ω st (a+g+work+ini+bg+sw+rot)):=by simpa only [all,first,Nat.add_assoc] using ok
    obtain ⟨u,read,_,paid⟩:=price w ω st n t logs sz _ U V Q up vp qp baseLim logLim nextLim a g work ini bg sw rot liveC grantC workC (initC funded) bgc swC rc block
    have minimal:steps≤u:=Nat.find_min' hit read
    exact (by exact_mod_cast minimal : (steps:ℝ)≤u).trans paid
  · intro u hu
    have native:(bankRun L ω st u).cells.support.card≤610*(1+n)+⌊S⌋₊+⌊T⌋₊+old:=by
      by_cases fr:u≤first
      · have val:=(peak1 u fr).2
        change _≤610*(1+n)+⌊S⌋₊+⌊T⌋₊+(m-sweptSlots m q ctl.age) at val
        rwa [age] at val
      · have jle:u-first≤bg+sw+rot:=by dsimp only [all] at shorter;omega
        have val:=peak2 (u-first) jle
        change _≤610*(1+n)+⌊S⌋₊+⌊T⌋₊+(m-sweptSlots m (phaseLength ctl.baseSize) ctl.age) at val
        rw [age,scale] at val
        rw [show u=first+(u-first) by omega,runAdd];exact val
    have hS:=Nat.floor_le (nonnegative aMem);have hT:=Nat.floor_le (nonnegative bMem)
    have h:((bankRun L ω st u).cells.support.card:ℝ)≤610*(1+(n:ℝ))+(⌊S⌋₊:ℕ)+(⌊T⌋₊:ℕ)+(old:ℝ):=by exact_mod_cast native
    linarith
theorem solution (c : ℝ) (e cap : ℕ) (hc : 1<c) (flush : Flushes cap)
    (linked : LinkedProgramSpec) (refines : LaneRefinement c e cap) (jobs : StreamingJobRunSpec)
    (queue : QueueBankKernelSpec) (frozen : FrozenSnapshotSpec) (sweep : RetirementBankSpec) :
    InstructionChargeOn c e cap (fun j=>0<j) ∧ ResidentChargeOn c e cap (fun j=>0<j) := by
  let core:StreamingJobStepSpec:=(bank_streaming_source_job (banked_source_coroutine (banked_source_instruction_step banked_source_data_correct).1)).1
  have full:=inclusive c e cap hc flush linked native_fifo_intercoin_trace core jobs bank_streaming_replay_ingress bank_phase_clock queue frozen sweep relocate_banked_registers
  constructor
  · intro K d R hk limit
    obtain ⟨C,cw,hC,bounds⟩:=full K d R hk limit
    refine ⟨C,cw,hC,?_⟩
    intro k hk1 σ valid w fit j hj positive
    cases j with
    | zero=>omega
    | succ i=>
      intro copies A B s t q r L ω v paired good m U V Q hu hv hq aTime bTime query
      obtain ⟨_,st,start,cert⟩:=bounds k hk1 σ valid w fit i hj copies ω v paired good
      have aR:=(phase_history_bounds k hk1 σ A.history A.start A.pivot i copies.1.schedule copies.1.activeFrom copies.1.activeUntil).1
      have bR:=(phase_history_bounds k hk1 σ B.history B.start B.pivot i copies.2.schedule copies.2.activeFrom copies.2.activeUntil).1
      have aMem:=limit k hk1 s A.history aR w copies.1.width (laneWords A.tag v)
      have bMem:=limit k hk1 t B.history bR w copies.2.width (laneWords B.tag v)
      obtain ⟨n,done,early,charge,_⟩:=cert (K*s) U K V Q _ _ (hk.le.trans hu) (hk.le.trans hv) hq aTime bTime
        (fun κ pat h=>query i κ pat rfl h) aMem bMem
      refine ⟨st,n,start,done,early,?_⟩
      simpa [m,L,q,r,B,t,Nat.succ_sub_one] using charge bTime.1
  · apply native_fifo_completed_trace_accounting c e cap hc (native_fifo_boot_resident_charge c e cap linked native_fifo_intercoin_trace core jobs)
    intro K d R hk limit
    obtain ⟨C,cw,hC,bounds⟩:=full K d R hk limit
    refine ⟨610,cw,by norm_num,?_⟩
    intro k hk1 σ valid w fit j hj positive
    cases j with
    | zero=>omega
    | succ i=>
      intro copies A B s t b L ω v paired good m
      obtain ⟨retired,st,start,cert⟩:=bounds k hk1 σ valid w fit i hj copies ω v paired good
      refine ⟨retired,?_⟩
      intro S T aMem bMem x atX n safe
      have same:st=x:=Option.some.inj (start.symm.trans atX);subst x
      have aR:=(phase_history_bounds k hk1 σ A.history A.start A.pivot i copies.1.schedule copies.1.activeFrom copies.1.activeUntil).1
      have bR:=phase_history_bounds k hk1 σ B.history B.start B.pivot i copies.2.schedule copies.2.activeFrom copies.2.activeUntil
      have fa:=good A.tag s A.history aR copies.1.width
      have fb:=good B.tag t B.history bR.1 copies.2.width
      obtain ⟨u,au⟩:=finiteCosts R _ k s A.history fa
      obtain ⟨v0,bv⟩:=finiteCosts R _ k t B.history fb
      have scaled:SourceJobTimes R (laneWords B.tag v) k t B.history ((v0:ℝ)*t) v0:=by
        refine ⟨?_,bv.2⟩
        obtain ⟨num,hnum,less⟩:=bv.1
        exact ⟨num,hnum,less.trans (le_mul_of_one_le_right (by positivity) (by exact_mod_cast (Nat.one_le_two_pow.trans bR.2.1)))⟩
      let F:=opTime R (laneWords A.tag v) [k,s] (A.history.map Op.words) A.history.length
      have fin:F≠⊤:=fa _ le_rfl
      have query:LeReal F ((u:ℝ)+(F.toNat:ℝ)):=⟨F.toNat,(ENat.natCast_toNat fin).symm,le_add_of_nonneg_left (Nat.cast_nonneg u)⟩
      obtain ⟨steps,done,_,_,peak⟩:=cert u u v0 v0 F.toNat S T (by positivity) (by positivity) (by positivity) au scaled (fun _ _ _=>query) aMem bMem
      exact peak n (by by_contra! h;exact safe _ h done)
