-- Prove2me | solution 1 for DynApproxIdx.Main.native_fifo_finishes_serviced_boundary
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-09T21:03:20.203983+00:00
-- url     : https://prove2.me/submissions/0dad8348-d67e-42f3-b529-3f5d49c3ab01

import Definitions.hex_a5.hex_ed.Def_DynApproxIdx_Main_NativeOperationServiceBoundary
import Theorems.hex_58.hex_16.Thm_DynApproxIdx_Main_native_fifo_completed_service_interval
import Theorems.hex_94.hex_15.Thm_DynApproxIdx_Main_native_fifo_observed_service_interval
import Theorems.hex_64.hex_b7.Thm_DynApproxIdx_Main_native_fifo_sweep_and_clock
import Theorems.hex_a6.hex_e1.Thm_DynApproxIdx_Main_native_fifo_rotates_snapshot_and_retirement
import Theorems.hex_8b.hex_ba.Thm_DynApproxIdx_Main_native_fifo_materialized_snapshot_at_rotation
import Theorems.hex_eb.hex_e9.Thm_DynApproxIdx_Main_native_fifo_starts_snapshot_history
import Theorems.hex_8a.hex_78.Thm_DynApproxIdx_Main_native_fifo_retired_lane_address_bound
import Theorems.hex_65.hex_a5.Thm_DynApproxIdx_Main_native_fifo_unallocated_lane_is_fresh
import Theorems.hex_c5.hex_6b.Thm_DynApproxIdx_Main_native_fifo_half_phase_progress
import Theorems.hex_2e.hex_c5.Thm_DynApproxIdx_Main_native_fifo_host_input_timeline
import Theorems.hex_0e.hex_fc.Thm_DynApproxIdx_Main_online_fifo_controller
import Theorems.hex_45.hex_12.Thm_DynApproxIdx_Main_canonical_replay_scripts
import Theorems.hex_5c.hex_7b.Thm_DynApproxIdx_Main_phase_history_bounds
import Theorems.hex_ff.hex_4d.Thm_DynApproxIdx_Main_materialize_phase_edit_log
import Theorems.hex_a4.hex_23.Thm_DynApproxIdx_Main_deferred_fifo_rounds
import Theorems.hex_90.hex_20.Thm_DynBrooks_bank_streaming_source_job
import Theorems.hex_e2.hex_bf.Thm_DynBrooks_banked_source_coroutine
import Theorems.hex_c2.hex_e2.Thm_DynBrooks_banked_source_instruction_step
import Theorems.hex_2f.hex_f8.Thm_DynBrooks_banked_source_data_correct
import Theorems.hex_d0.hex_a6.Thm_DynBrooks_relocate_banked_registers
open DynBrooks DynApproxIdx.Main DynApproxIdx.Main.NativeFIFO DynApproxIdx.Main.NativeFIFO.SnapshotArenas
set_option maxHeartbeats 1500000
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


private theorem key {w b i : ℕ} (u : BankConfig w) : i∈bankKeys u b ↔ u.cells (b,i)≠0:=by
  unfold bankKeys;simp [Finset.mem_image,Prod.exists,Finsupp.mem_support_iff]

private theorem fromRead {w : ℕ} (L : BankProgram) (ω : ℕ→BitVec w) (s : BankConfig w) (a : ℕ)
    (openNow:¬BankCompleted L (bankRun L ω s a)) (h:∃ t,BankCompleted L (bankRun L ω s t)) :
    ∃ b,BankCompleted L (bankRun L ω (bankRun L ω s a) b):=by
  obtain ⟨t,done⟩:=h;have later:a ≤ t:=by by_contra ng;exact noEarly L ω s a openNow t (by omega) done
  obtain ⟨b,rfl⟩:=Nat.exists_eq_add_of_le later
  exact ⟨b,(runAdd L ω s a b) ▸ done⟩

private theorem viewExt {w} (c d : BankConfig w) (same:∀i,c.cells (snapshotBank,i)=d.cells (snapshotBank,i)):
    workerView c 0=workerView d 0:=by
  have eq:(fun i=>c.cells (snapshotBank,i))=(fun i=>d.cells (snapshotBank,i)):=funext same
  unfold workerView;rw [eq]


private theorem workerFrame {w} (R : Program) (h : History w) (s age : ℕ) (f : FrozenTask) (edits : List Op) (c d : BankConfig w)
    (old:h.AtAge R s age f edits c) (low:∀r∈([90,91,92,93,94,100,102]:List ℕ),d.cpu.mem r=c.cpu.mem r)
    (high:∀ i<seededSnapshot.length,d.cpu.mem (workerMarks R+i)=c.cpu.mem (workerMarks R+i))
    (words:∀i,d.cells (snapshotBank,i)=c.cells (snapshotBank,i)):h.AtAge R s age f edits d:=by
  obtain ⟨⟨a,b,c0,d0,e⟩,quota,ready,marks,data,log⟩:=old
  exact ⟨⟨(low _ (by decide)).trans a,(low _ (by decide)).trans b,(low _ (by decide)).trans c0,
      (low _ (by decide)).trans d0,(low _ (by decide)).trans e⟩,(low _ (by decide)).trans quota,(low _ (by decide)).trans ready,
      fun i hi=>(high i hi).trans (marks i hi),fun i hi=>(words i).trans (data i hi),viewExt d c words ▸ log⟩


private theorem initFrame {w} (R : Program) (k s slice age : ℕ) (η : ℕ→BitVec w) (bg : Fin 3) (tag : ℕ) (seen : ℕ→ℕ→ℕ)
    (past : List Op) (c d : BankConfig w) (old:InitializerAt R k s slice age η bg tag seen past c)
    (low:∀r∈([103,104,105,106,107]:List ℕ),d.cpu.mem r=c.cpu.mem r)
    (high:∀i<R.length,d.cpu.mem (sourceMarks R bg+i)=c.cpu.mem (sourceMarks R bg+i))
    (data:∀a,d.cells (bg.val,a)=c.cells (bg.val,a)) (coins:seen d.cpu.coinPos tag=seen c.cpu.coinPos tag) :
    InitializerAt R k s slice age η bg tag seen past d:=by
  have marked (x:Config w) (rep:LaneBank R bg seen tag c x):LaneBank R bg seen tag d x:=
    ⟨fun i hi=>(high i hi).trans (rep.1 i hi),fun a=>(data a).trans (rep.2.1 a),coins.trans rep.2.2⟩
  rcases old with ⟨flag,early,emp,live,rep,len,vals⟩|⟨flag,N,l,done,bit,y,st,closed,rep⟩
  · left;refine ⟨(low _ (by decide)).trans flag,early,emp,live,marked _ rep,len,vals.1,(low _ (by decide)).trans vals.2.1,?_⟩
    intro i hi;have bound:i<2:=by omega
    exact (low _ (by change 104+i∈_;interval_cases i <;>decide)).trans (vals.2.2 i hi)
  · exact Or.inr ⟨(low _ (by decide)).trans flag,N,l,done,bit,y,st,closed,marked y rep⟩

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

private theorem max_test (xs : List ℕ) (a b : ℕ) :
    xs.foldl max a ≤ b ↔ a ≤ b ∧ ∀ x∈xs,x ≤ b:=by
  induction xs generalizing a with
  | nil=>simp
  | cons x xs ih=>simp [ih,and_assoc]

private theorem boundSize (k : ℕ) (σ : List Op) (i : ℕ) (hi:i ≤ σ.length) :
    prefixSize k σ i ≤ maxLen k σ:=by
  have h:=((max_test _ _ _).mp (show maxLen k σ ≤ maxLen k σ from le_rfl))
  exact max_le (h.2 _ (List.mem_map.mpr ⟨i,List.mem_range.mpr (by omega),rfl⟩)) h.1

private theorem releasedClean (o : Op) : (releasedEdit (some o)).length ≤ 1 ∧ ∀ a∈releasedEdit (some o),keepsOp false a=true:=by
  cases o <;>simp [releasedEdit,keepsOp]

private theorem controllerEdits (k cap : ℕ) (σ : List Op) (j : ℕ) :
    let s:=(onlineReplay k cap σ j).1;s.logRev.length ≤ s.age ∧ ∀a∈s.queue.edits,keepsOp false a=true:=by
  let P:=fun p:ReplayController×ReplayGhost=>p.1.logRev.length ≤ p.1.age ∧ ∀a∈p.1.queue.edits,keepsOp false a=true
  have move (p : ReplayController×ReplayGhost) (o : Op) (prior:P p): P (replayTransition k cap p o):=by
    rcases prior with ⟨log,clean⟩
    obtain ⟨ln,arr⟩:=releasedClean o
    cases sw:p.1.switches with
    | true=>simp [P,replayTransition,ReplayController.advance,sw]
    | false=>
      simp only [P,replayTransition,ReplayController.advance,sw,Bool.false_eq_true,if_false,List.length_append]
      constructor
      · omega
      · intro a ha;have member:=List.mem_of_mem_drop ha
        rcases List.mem_append.mp member with l|r
        · exact clean a l
        · exact arr a r
  have sweep (ops : List Op) (p : ReplayController×ReplayGhost) (h:P p):P (ops.foldl (replayTransition k cap) p):=by
    induction ops generalizing p with
    | nil=>exact h
    | cons o ops ih=>exact ih _ (move _ o h)
  exact sweep _ _ (by simp [P,replayInitial,ReplayController.initial])

private abbrev runText (T : List ℕ) (os : List Op) := os.foldl (fun t o => o.apply t) T


private theorem valid_append (T : List ℕ) (a b : List Op) :
    ValidFrom T (a ++ b) ↔ ValidFrom T a ∧ ValidFrom (runText T a) b := by
  induction a generalizing T with
  | nil => simp [ValidFrom]
  | cons o a ih => simp [ValidFrom, ih, and_assoc, runText]


private theorem at_next (σ : List Op) {i : ℕ} (hi : i < σ.length) :
    textAt σ (i+1) = σ[i].apply (textAt σ i) := by
  rw [textAt, List.take_succ_eq_append_getElem hi, List.foldl_append]
  rfl


private theorem valid_next {σ : List Op} (hv : ValidSeq σ) {i : ℕ} (hi : i < σ.length) :
    σ[i].Valid (textAt σ i) := by
  have H := (valid_append [] (σ.take i) (σ.drop i)).mp (by simpa [ValidSeq] using hv)
  have he : σ.drop i = σ[i] :: σ.drop (i+1) := List.drop_eq_getElem_cons hi
  rw [he] at H
  exact H.2.1


private theorem nextLen (T : List ℕ) (o : Op) : TextScan.nextLength T.length o = (o.apply T).length := by
  cases o with
  | qry q pat => rfl
  | del p =>
    by_cases h : p<T.length
    · simp [TextScan.nextLength,Op.apply,h,List.length_eraseIdx_of_lt h]
    · simp [TextScan.nextLength,Op.apply,h,List.eraseIdx_of_length_le (by omega : T.length≤p)]
  | ins p x => simp [TextScan.nextLength,Op.apply]; omega



private theorem foldLen (T : List ℕ) (xs : List Op) :
    xs.foldl TextScan.nextLength T.length=(xs.foldl (fun t o=>o.apply t) T).length:=by
  induction xs generalizing T with
  | nil=>rfl
  | cons o xs ih=>simp only [List.foldl_cons,nextLen];exact ih _

private theorem logLength (k cap : ℕ) (σ : List Op) (i u v : ℕ) (s : ReplayController) (g : ReplayGhost) (h:ControllerMatches k σ cap i u v s g) :
    s.frozen.view.length=s.baseLength ∧ s.logRev.reverse.foldl TextScan.nextLength s.baseLength=s.textLength:=by
  have base:s.frozen.view.length=s.baseLength:=by rw [h.frozen,h.baseLength]
  exact ⟨base,by rw [←base,foldLen,h.logMeaning,h.textLength]⟩

private theorem tagDiff (k : ℕ) (σ : List Op) (i : ℕ) :
    (liveScript k σ (i+1)).tag≠(backgroundScript k σ (i+1)).tag:=by
  have order (j : ℕ):let v:=phaseStarts k σ j;v.1 ≤ v.2 ∧ v.2 ≤ j ∧ (v.2=0 ∨ v.1<v.2):=by
    induction j with
    | zero=>simp [phaseStarts]
    | succ j ih=>
      obtain ⟨u,v,eq⟩:∃u v,phaseStarts k σ j=(u,v):=⟨_,_,(Prod.eta _).symm⟩
      simp only [eq] at ih
      simp only [phaseStarts,eq]
      split <;>simp_all <;>omega
  obtain ⟨u,v,eq⟩:∃u v,phaseStarts k σ i=(u,v):=⟨_,_,(Prod.eta _).symm⟩
  have h:=order i;rw [eq] at h
  simp only [liveScript,backgroundScript,Nat.add_sub_cancel,eq];split <;>omega

private theorem sourceRanges (R : Program) (a b : Fin 3) (neq:a≠b) (j : ℕ) (hj:j<R.length) :
    sourceMarks R a+j<sourceMarks R b ∨ sourceMarks R b+R.length ≤ sourceMarks R a+j:=by
  fin_cases a <;>fin_cases b <;>simp [sourceMarks] at * <;>omega

private theorem workerHigh (R : Program) (b : Fin 3) (j : ℕ) :
    sourceMarks R b+R.length ≤ workerMarks R+j:=by fin_cases b <;>simp [sourceMarks,workerMarks] <;>omega

private theorem sourceLow (R : Program) (b : Fin 3) (j : ℕ) (hj:j<R.length) :
    sourceMarks R b+j<workerMarks R:=by fin_cases b <;>simp [sourceMarks,workerMarks] <;>omega

private theorem bankKeyEq {w : ℕ} (a b : BankConfig w) (g : ℕ) (same:∀i,a.cells (g,i)=b.cells (g,i)):
    bankKeys a g=bankKeys b g:=by
  have key (z : BankConfig w) (i : ℕ):i∈bankKeys z g ↔ z.cells (g,i)≠0:=by
    unfold bankKeys;simp [Finset.mem_image,Prod.exists,Finsupp.mem_support_iff]
  ext i;rw [key,key,same]
private theorem cursorBound (k cap:ℕ) (σ:List Op) (u r:ℕ) : (deferredQueue k σ u cap r).cursor≤ snapshotJobs k (textAt σ u):=by
  induction r with
  | zero=>exact Nat.zero_le _
  | succ r ih=>simp only [deferredQueue,DeferredQueue.next,DeferredQueue.fromSnapshot];omega

private theorem issueEq (k cap:ℕ) (s:ReplayController) (o:Op) :
    s.queue.issue k s.frozen.view (s.quota cap) (releasedEdit (some o))=s.issue k cap o:=by
  unfold ReplayController.issue;split
  · rename_i h;rw [h];simp [DeferredQueue.issue,DeferredQueue.fromSnapshot,snapshotBatch]
  · rfl

private theorem ceiling (n:ℕ):2^Nat.clog 2 n≤2*n+1:=by
  by_cases small:n≤1
  · interval_cases n <;> decide
  · have high:=Nat.clog_pos (b:=2) (by decide) (show 1<n by omega)
    have lower:=Nat.pow_pred_clog_lt_self (b:=2) (by decide) (show 1<n by omega)
    generalize hn:Nat.clog 2 n=z at high lower ⊢
    cases z with
    | zero=>omega
    | succ z=>simp only [Nat.pred_succ,pow_succ] at lower ⊢;omega


private theorem finalState {w} (L:BankProgram) (ω:ℕ→BitVec w) (c:BankConfig w) (t:ℕ) (done:BankCompleted L (bankRun L ω c t)) :
    bankComplete L ω c=some (bankRun L ω c t):=by
  classical
  have fin:∃j,BankCompleted L (bankRun L ω c j):=⟨t,done⟩
  have head:=Nat.find_spec fin
  have le:=Nat.find_min' fin done
  obtain ⟨d,hd⟩:=Nat.exists_eq_add_of_le le
  unfold bankComplete;rw [dif_pos fin,hd,runAdd L ω c (Nat.find fin) d,bankFixed L ω _ (blockedStep _ _ _ head)]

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

private theorem stateSucc {w : ℕ} (L : BankProgram) (ω : ℕ→BitVec w) (k : ℕ) (σ : List Op) (i : ℕ) (o : Op) (ho:σ[i]?=some o) :
    boundaryState L ω k σ (i+1)=(boundaryState L ω k σ i).bind (fun c=>bankComplete L ω (bankFeed c o.words)) :=by
  have atOp:(σ.map Op.words)[i]?=some o.words:=by simp [List.getElem?_map,ho]
  have inRange:i < (σ.map Op.words).length:=(List.getElem?_eq_some_iff.mp atOp).choose
  have same:(σ.map Op.words)[i]=o.words:=(List.getElem?_eq_some_iff.mp atOp).choose_spec
  unfold boundaryState;rw [List.take_succ_eq_append_getElem inRange,feedsAppend,same]
  cases bankStateFrom L ω (bankComplete L ω (bankInit w [k])) ((σ.map Op.words).take i) with
  | none=>rfl
  | some d=>simp only [Option.bind_some,bankStateFrom];cases bankComplete L ω (bankFeed d o.words) <;>rfl

private theorem textNext {σ : List Op} {i : ℕ} {o : Op} (ho : σ[i]? = some o) :
    textAt σ (i+1) = o.apply (textAt σ i) := by
  obtain ⟨hl,he⟩ := List.getElem?_eq_some_iff.mp ho
  rw [textAt,List.take_succ_eq_append_getElem hl,List.foldl_append]
  exact he ▸ rfl


private theorem logPush (old : List Op) (T : List ℕ) (o : Op) :
    (releasedEdit (some o)++old).reverse.foldl (fun t a => a.apply t) T =
    o.apply (old.reverse.foldl (fun t a => a.apply t) T) := by
  cases o <;> simp [releasedEdit,Op.apply,List.foldl_append]


private theorem advances (k cap : ℕ) (σ : List Op) (i : ℕ) (o : Op) (ho : σ[i]?=some o) :
    onlineReplay k cap σ (i+1) = replayTransition k cap (onlineReplay k cap σ i) o := by
  obtain ⟨hl,he⟩ := List.getElem?_eq_some_iff.mp ho
  simp [onlineReplay,List.take_succ_eq_append_getElem hl,List.foldl_append,he]

private theorem finiteBudgets {w : ℕ} (R:Program) (η:ℕ→BitVec w) (k s:ℕ) (ops:List Op) (pos:1 ≤ s)
    (fin:∀j ≤ ops.length,opTime R η [k,s] (ops.map Op.words) j≠⊤) :
    ∃ B:ℝ,SourceJobTimes R η k s ops (B*s) B:=by
  let f:=fun j=>(opTime R η [k,s] (ops.map Op.words) j).toNat
  let xs:=(List.range (ops.length+1)).map f
  let m:=xs.foldl max 0
  have large j (le:j ≤ ops.length):f j ≤ m:=(max_test xs 0 m).mp le_rfl |>.2 _ (List.mem_map.mpr ⟨j,List.mem_range.mpr (by omega),rfl⟩)
  have time j (le:j ≤ ops.length):LeReal (opTime R η [k,s] (ops.map Op.words) j) m:=
    ⟨f j,(ENat.natCast_toNat_eq_self.mpr (fin j le)).symm,by exact_mod_cast large j le⟩
  refine ⟨(m:ℝ),?_,?_⟩
  · obtain ⟨a,eq,bd⟩:=time 0 (Nat.zero_le _)
    exact ⟨a,eq,bd.trans (le_mul_of_one_le_right (Nat.cast_nonneg _) (by exact_mod_cast pos))⟩
  · intro j o ho _;exact time (j+1) (List.getElem?_eq_some_iff.mp ho).choose
private theorem beforeBatches (core:StreamingJobStepSpec) (jobs:StreamingJobRunSpec) (linked:LinkedProgramSpec) (scan:OracleScanSpec)
    (R:Program) (cap slice k d:ℕ) (flush:Flushes cap) (hk:1 ≤ k) (σ:List Op) (valid:ValidSeq σ) (last i:ℕ)
    (o:Op) (got:σ[i]?=some o) {w:ℕ} (width:cap+2*maxLen k σ+20<2^(w-1)) (adm:2*d*widthReq k σ ≤ w) (ω v:ℕ→BitVec w)
    (c:BankConfig w) (cst:ℝ) (e:ℕ) (K:ℝ) (limits:SourceLimit cst e K d R) :
    let op:=i+1;let L:=program R cap slice;let loc:=address R cap slice;let B:=backgroundScript k σ op
    let ask:=oracle R cap slice k σ last w;let init:=initialCursor w k;let seen:=fun r=>(virtualLanes ask init v r).seen
    let reach:=fun u:BankConfig w=>∃r,(hostTick L (σ.map Op.words) last ω)^[r] init=⟨op,u⟩
    let p:=onlineReplay k cap σ i;let s:=p.1;let g:=p.2;let η:=laneWords B.tag v;let size:=prefixSize k σ B.start;let bg:=s.roles.background
    let O:=otherBankCells c bg.val;let lane:=ServiceBatch.Lane R η k size B.history bg B.tag O seen reach c
    let ar:=releasedEdit (some o);let next:=s.queue.next (snapshotJobs k s.frozen.view) (s.quota cap) ar
    DemandMatches (demand R cap slice k σ last w) ω v → reach c → ServiceBoundary R cap slice k σ last i ω v o c →
    c.cpu.pc=loc .serve → c.cpu.mem Reg.initReady=1 → OperationReturns L R k d ω v c →
    ∃ head t,head+(s.queue.edits++ar).length=(s.logRev.reverse++ar).length ∧ let u:=bankRun L ω c t
      u.cpu.pc=loc .sweep ∧ u.cpu.input=[] ∧ u.cpu.output=c.cpu.output ∧ lane (g.background++s.issue k cap o) u ∧
      ServiceBatch.Ready k s.frozen.view bg u next.cursor (head+((s.queue.edits++ar).length-next.edits.length)) (s.quota cap-(s.issue k cap o).length) next.edits ∧
      ∀j ≤ t,¬BankCompleted L (bankRun L ω c j):=by
  intro op L loc B ask init seen reach p s g η size bg O lane ar next paired rc data pc flag returning
  obtain ⟨_,empty,_,_,_,_,_,_,_,initializer,_,⟨head,hlen,ready⟩,_⟩:=data
  have law:=online_fifo_controller k cap σ (flush k hk σ valid) i (List.getElem?_eq_some_iff.mp got).choose.le
  have sIs:s.baseSize=size:=law.1.baseSize
  have snap:s.frozen.view=textAt σ B.start:=law.1.frozen
  have qIs:s.queue=deferredQueue k σ B.start cap (i-B.start):=law.1.queue
  have atI:i< σ.length:=(List.getElem?_eq_some_iff.mp got).choose
  have B_le:B.start ≤ i:=law.1.started
  have fitS:size ≤ maxLen k σ:=boundSize k σ _ (by omega)
  have sMin:1 ≤ size:=le_trans (Nat.succ_le_of_lt (pow_pos (by decide) k)) (le_max_right _ _)
  have lim:snapshotJobs k s.frozen.view ≤ 2*size:=by rw [snap];change size+(size-_) ≤ 2*size;omega
  have cursor:s.queue.cursor ≤ snapshotJobs k s.frozen.view:=by rw [qIs,snap];exact cursorBound ..
  have qSmall:s.quota cap ≤ cap:=by unfold ReplayController.quota;split <;>omega
  have lens:s.logRev.length ≤ s.age:=(controllerEdits k cap σ i).1
  have short:ar.length ≤ 1:=(releasedClean o).1
  have age:s.age< phaseLength size:=law.1.age ▸ law.1.beforeEnd
  have fit:max 2 (max (s.quota cap) (max s.queue.cursor (max (snapshotJobs k s.frozen.view) (head+(s.queue.edits++ar).length))))<2^(w-1):=by
    change head+(s.queue.edits++ar).length=(s.logRev.reverse++ar).length at hlen
    rw [hlen,List.length_append,List.length_reverse];unfold phaseLength at age;omega
  have pref:g.background++s.queue.issue k s.frozen.view (s.quota cap) ar<+:B.history:=by rw [issueEq];exact (law.2 o got).2
  have pre:g.background<+:B.history:=(List.prefix_append _ _).trans pref
  have wp:0< w:=by cases w <;>simp_all
  have ne:(1:BitVec w)≠0:=by intro he;have H:=congrArg BitVec.toNat he;simp [wp.ne'] at H
  have begin:lane g.background c:=by
    rcases initializer with ⟨notReady,_⟩|⟨_,n,nfirst,done,saved,x,src,cl,dataX⟩
    · exact (ne (flag.symm.trans notReady)).elim
    · refine ⟨rc,empty,ready.one,ready.zero,le_rfl,fun _ _ _ _=>rfl,fun _ _ _ _ _=>rfl,fun _ _=>rfl,x,?_,cl,dataX.1,dataX.2.1,dataX.2.2⟩
      obtain ⟨rest,eq⟩:=pre
      change stateAt R η [k,s.baseSize] (g.background.map Op.words) g.background.length=some x at src
      rw [sIs] at src;rw [←eq];simpa [stateAt,List.take_of_length_le (show (g.background.map Op.words).length ≤ g.background.length by simp)] using src
  have emit:s.queue.issue k s.frozen.view (s.quota cap) ar=s.issue k cap o:=issueEq ..
  refine ⟨head,?_⟩
  rcases returning with good|observed
  · have active:ScriptAdmissible k σ d w i B:=(canonical_replay_scripts k σ valid d w op adm (by omega)).2.1
    have accepted:RestrictedSeq k size B.history:=(phase_history_bounds k hk σ B.history B.start B.pivot i active.schedule active.activeFrom active.activeUntil).1
    obtain ⟨V,times⟩:=finiteBudgets R η k size B.history sMin (good B.tag size B.history accepted active.width)
    let T:=max (K*size*scaleWork cst e k size) (c.cells.support.card:ℝ)
    have mems:SourceJobCells R η k size B.history T:=by
      intro j within val hv n hn
      obtain ⟨a,eq,bd⟩:=limits k hk size B.history accepted w active.width η j within val hv n hn
      exact ⟨a,eq,bd.trans (le_max_left _ _)⟩
    have card:c.cells.support.card ≤ O+⌊T⌋₊:=by have b:c.cells.support.card ≤ ⌊T⌋₊:=Nat.le_floor (le_max_right _ _);omega
    obtain ⟨t,_,p,inp,out,state,queue,safe⟩:=native_fifo_completed_service_interval core jobs linked scan R cap slice k size σ last op w ω v bg O c B.history V V T
      (by omega) paired times mems s.frozen.view (s.quota cap) head s.queue ar g.background c ready pc fit begin card pref
    rw [emit] at state queue
    exact ⟨t,hlen,p,inp,out,state,queue,fun j hj=>(safe j hj).1⟩
  · obtain ⟨t,p,inp,out,state,queue,safe,_⟩:=native_fifo_observed_service_interval core jobs linked scan R cap slice k size σ last op w ω v bg O c B.history
      (by omega) paired s.frozen.view (s.quota cap) head s.queue ar g.background c ready pc fit begin observed pref
    rw [emit] at state queue
    exact ⟨t,hlen,p,inp,out,state,queue,safe⟩

private structure Held {w : ℕ} (R:Program) (cap slice k:ℕ) (σ:List Op) (ω v:ℕ→BitVec w) (o:Op)
    (s:ReplayController) (g:ReplayGhost) (A B:ReplayScript) (seen:ℕ→ℕ→ℕ) (c:BankConfig w) : Prop where
  fixed : ∀r n,(r,n)∈phaseFixed k cap slice w → c.cpu.mem r=BitVec.ofNat w n
  length : c.cpu.mem 3=BitVec.ofNat w (TextScan.nextLength s.textLength o)
  newLength : c.cpu.mem Reg.newLength=BitVec.ofNat w (TextScan.nextLength s.textLength o)
  openCount : c.cpu.mem Reg.openCount=BitVec.ofNat w (s.logRev.reverse++releasedEdit (some o)).length
  frozenCount : c.cpu.mem Reg.frozenCount=BitVec.ofNat w s.frozen.logRev.length
  base : c.cpu.mem Reg.baseLength=BitVec.ofNat w s.frozen.view.length
  worker : ∃ h:History w,h.previousScale=prefixSize k σ A.start ∧ h.Launch k σ s.frozen s.baseSize ∧
    h.AtAge R s.baseSize (s.age+1) s.frozen (s.logRev.reverse++releasedEdit (some o)) c
  init : InitializerAt R k s.baseSize slice (s.age+1) (laneWords B.tag v) s.roles.background B.tag seen (g.background++s.issue k cap o) c
  live : ∃ x,stateAt R (laneWords A.tag v) [k,prefixSize k σ A.start] ((g.live++[o]).map Op.words) (g.live++[o]).length=some x ∧
    IsCompleted R x ∧ LaneBank R s.roles.live seen A.tag c x
  queue : let ar:=releasedEdit (some o);let next:=s.queue.next (snapshotJobs k s.frozen.view) (s.quota cap) ar
    ∃ head,head+next.edits.length=(s.logRev.reverse++ar).length ∧ c.cpu.mem Reg.head=BitVec.ofNat w head ∧ c.cpu.mem Reg.tail=BitVec.ofNat w (head+next.edits.length) ∧
      c.cpu.mem Reg.snapCursor=BitVec.ofNat w next.cursor ∧ c.cpu.mem Reg.snapLimit=BitVec.ofNat w (snapshotJobs k s.frozen.view) ∧
      ∀ a,queueRead c.cells queueBank a=if head ≤ a then ((next.edits.map (ServiceBatch.slot w))[a-head]?).getD default else default
  sweep : c.cpu.mem Reg.sweepQuota=BitVec.ofNat w (sweepQuota (retiredCells (program R cap slice) ω k σ B.start) (phaseLength s.baseSize))
  beyond : ∀b>6,∀a,c.cells (b,a)=0

private theorem toRetirement (core:StreamingJobStepSpec) (jobs:StreamingJobRunSpec) (linked:LinkedProgramSpec) (scan:OracleScanSpec)
    (R:Program) (cap slice k d:ℕ) (flush:Flushes cap) (hk:1 ≤ k) (σ:List Op) (valid:ValidSeq σ) (last i:ℕ)
    (o:Op) (got:σ[i]?=some o) {w:ℕ} (width:cap+2*maxLen k σ+20<2^(w-1)) (adm:2*d*widthReq k σ ≤ w) (ω v:ℕ→BitVec w)
    (c:BankConfig w) (cst:ℝ) (e:ℕ) (K:ℝ) (limits:SourceLimit cst e K d R) :
    let op:=i+1;let L:=program R cap slice;let loc:=address R cap slice;let A:=liveScript k σ op;let B:=backgroundScript k σ op
    let ask:=oracle R cap slice k σ last w;let init:=initialCursor w k;let seen:=fun r=>(virtualLanes ask init v r).seen
    let reach:=fun u:BankConfig w=>∃r,(hostTick L (σ.map Op.words) last ω)^[r] init=⟨op,u⟩
    let p:=onlineReplay k cap σ i;let s:=p.1;let g:=p.2;let m:=retiredCells L ω k σ B.start
    DemandMatches (demand R cap slice k σ last w) ω v → reach c → ServiceBoundary R cap slice k σ last i ω v o c → OperationReturns L R k d ω v c →
    ∃t,let u:=bankRun L ω c t
      u.cpu.pc=loc .sweep ∧ u.cpu.input=[] ∧ reach u ∧ Held R cap slice k σ ω v o s g A B seen u ∧ NativeClockHeader u s ∧
      (bankKeys u s.roles.retired.val).card=m-sweptSlots m (phaseLength s.baseSize) s.age:=by
  intro op L loc A B ask init seen reach p s g m paired rc represented returning
  let η:=laneWords B.tag v;let size:=prefixSize k σ B.start;let bg:=s.roles.background
  let ar:=releasedEdit (some o);let next:=s.queue.next (snapshotJobs k s.frozen.view) (s.quota cap) ar
  have law:=online_fifo_controller k cap σ (flush k hk σ valid) i (List.getElem?_eq_some_iff.mp got).choose.le
  have scale:s.baseSize=size:=law.1.baseSize
  have ne:s.roles.live≠bg:=law.1.distinct.1
  have re:s.roles.retired≠bg:=law.1.distinct.2.1.symm
  have tag:A.tag≠B.tag:=tagDiff k σ i
  have wp:0< w:=by cases w <;>simp_all
  have non:(1:BitVec w)≠0:=by intro he;have H:=congrArg BitVec.toNat he;simp [wp.ne'] at H
  have representedCopy:=represented
  obtain ⟨entry,empty,fixed,clock,len,newLen,openCount,frozenCount,work,initB,live,qi,sweep,old,beyond⟩:=representedCopy
  rcases entry with ⟨pc,flag⟩|⟨pc,inactive⟩
  · obtain ⟨head,t,hlen,ep,inp,out,lane,wf,early⟩:=beforeBatches core jobs linked scan R cap slice k d flush hk σ valid last i o got width adm ω v c cst e K limits paired rc represented pc flag returning
    let u:=bankRun L ω c t
    have low:128 ≤ sourceMarks R bg:=by simp [sourceMarks]
    have frame (r:ℕ) (a:2 ≤ r) (b:r<16 ∨22 ≤ r) (hi:r<128) (free:r∉([24,25,64,68,69,70,98,109]:List ℕ)) : u.cpu.mem r=c.cpu.mem r:=
      lane.regs r a b free (Or.inl (lt_of_lt_of_le hi low))
    have fix (r n:ℕ) (member:(r,n)∈phaseFixed k cap slice w):u.cpu.mem r=BitVec.ofNat w n:=by
      apply (frame r _ _ _ _).trans (fixed r n member) <;>simp [phaseFixed] at member <;>
        rcases member with h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h <;>rcases h with ⟨rfl,_⟩ <;>decide
    have sourceBank (j:Fin 3) (neq:j≠bg) (a:ℕ):u.cells (j.val,a)=c.cells (j.val,a):=lane.banks _ (fun h=>neq (Fin.ext h)) (by simp;omega) a
    obtain ⟨h,hs,launch,hist⟩:=work
    have newWorker:h.AtAge R s.baseSize (s.age+1) s.frozen (s.logRev.reverse++ar) u:=by
      apply workerFrame R h _ _ _ _ c u hist
      · intro r hr;apply frame <;>simp at hr ⊢ <;>omega
      · intro j hj;have high:128 ≤ workerMarks R:=by simp [workerMarks]
        exact lane.regs (workerMarks R+j) (by omega) (by omega) (by simp;omega) (Or.inr (workerHigh R bg j))
      · exact lane.banks snapshotBank (by change 3≠bg.val;omega) (by decide)
    have src := lane.source
    obtain ⟨x,atX,closed,mx,dx,cx⟩:=src
    have prefixBg:g.background++s.issue k cap o<+:B.history:=(law.2 o got).2
    have seq:stateAt R η [k,s.baseSize] ((g.background++s.issue k cap o).map Op.words) (g.background++s.issue k cap o).length=some x:=by
      let pre:=g.background++s.issue k cap o
      change stateAt R η [k,size] (B.history.map Op.words) pre.length=some x at atX
      change stateAt R η [k,s.baseSize] (pre.map Op.words) pre.length=some x
      obtain ⟨rest,eq⟩:=prefixBg;change pre++rest=B.history at eq
      rw [←eq] at atX;rw [scale];simp only [stateAt,List.map_append] at atX ⊢
      have count:pre.length=(pre.map Op.words).length:=by simp
      rw [count,List.take_left] at atX
      rw [count,List.take_of_length_le le_rfl];exact atX

    have newInit:InitializerAt R k s.baseSize slice (s.age+1) η bg B.tag seen (g.background++s.issue k cap o) u:=by
      rcases initB with ⟨wrong,_⟩|⟨_,N,run,first,ready,_⟩
      · exact (non (flag.symm.trans wrong)).elim
      · exact Or.inr ⟨(frame _ (by decide) (by decide) (by decide) (by decide)).trans flag,N,run,first,ready,x,seq,closed,mx,dx,cx⟩
    obtain ⟨y,atY,cl,ly⟩:=live
    have ly':LaneBank R s.roles.live seen A.tag u y:=by
      refine ⟨?_,fun a=>(sourceBank _ ne a).trans (ly.2.1 a),(lane.coins A.tag tag).trans ly.2.2⟩
      intro j hj
      have high:128 ≤ sourceMarks R s.roles.live:=by simp [sourceMarks]
      exact (lane.regs (sourceMarks R s.roles.live+j) (by omega) (by omega) (by simp;omega) (sourceRanges R _ _ ne j hj)).trans (ly.1 j hj)
    have hdr:NativeClockHeader u s:=by
      obtain ⟨age,rounds,live,bg,ret,size⟩:=clock
      exact ⟨(frame _ (by decide) (by decide) (by decide) (by decide)).trans age,(frame _ (by decide) (by decide) (by decide) (by decide)).trans rounds,
        (frame _ (by decide) (by decide) (by decide) (by decide)).trans live,(frame _ (by decide) (by decide) (by decide) (by decide)).trans bg,
        (frame _ (by decide) (by decide) (by decide) (by decide)).trans ret,(frame _ (by decide) (by decide) (by decide) (by decide)).trans size⟩
    have short:next.edits.length ≤ (s.queue.edits++ar).length:=by simp [next,DeferredQueue.next]
    change head+(s.queue.edits++ar).length=(s.logRev.reverse++ar).length at hlen
    have offset:head+((s.queue.edits++ar).length-next.edits.length)+next.edits.length=(s.logRev.reverse++ar).length:=by omega
    refine ⟨t,ep,inp,lane.reached,⟨fix,(frame _ (by decide) (by decide) (by decide) (by decide)).trans len,(frame _ (by decide) (by decide) (by decide) (by decide)).trans newLen,
      (frame _ (by decide) (by decide) (by decide) (by decide)).trans openCount,(frame _ (by decide) (by decide) (by decide) (by decide)).trans frozenCount,
      wf.size,⟨h,hs,launch,newWorker⟩,newInit,⟨y,atY,cl,ly'⟩,⟨_,offset,wf.head,wf.tail,wf.cursor,wf.limit,wf.queue⟩,
      (frame _ (by decide) (by decide) (by decide) (by decide)).trans sweep,?_⟩,hdr,(congrArg Finset.card (bankKeyEq u c _ (sourceBank _ re))).trans old⟩
    intro b hb a;exact (lane.banks b (by omega) (by simp;omega) a).trans (beyond b hb a)
  · change s.quota cap=0 at inactive
    have no:s.issue k cap o=[]:=by simp [ReplayController.issue,inactive]
    have nextEq:next=⟨s.queue.cursor,s.queue.edits++ar⟩:=by simp [next,DeferredQueue.next,DeferredQueue.fromSnapshot,inactive]
    have init':InitializerAt R k s.baseSize slice (s.age+1) η bg B.tag seen (g.background++s.issue k cap o) c:=by rw [no,List.append_nil];exact initB
    obtain ⟨head,hlen,wf⟩:=qi
    refine ⟨0,pc,empty,rc,⟨fixed,len,newLen,openCount,frozenCount,wf.size,work,init',live,?_,sweep,beyond⟩,clock,old⟩
    change ∃ head,head+next.edits.length=(s.logRev.reverse++ar).length ∧ c.cpu.mem Reg.head=BitVec.ofNat w head ∧ c.cpu.mem Reg.tail=BitVec.ofNat w (head+next.edits.length) ∧ c.cpu.mem Reg.snapCursor=BitVec.ofNat w next.cursor ∧ c.cpu.mem Reg.snapLimit=BitVec.ofNat w (snapshotJobs k s.frozen.view) ∧ ∀a,queueRead c.cells queueBank a=if head ≤ a then ((next.edits.map (ServiceBatch.slot w))[a-head]?).getD default else default
    rw [nextEq];exact ⟨head,hlen,wf.head,wf.tail,wf.cursor,wf.limit,wf.queue⟩

private theorem moments (k cap : ℕ) (σ : List Op) (i : ℕ) (o:Op) (got:σ[i]?=some o) (hk:1 ≤ k) (valid:ValidSeq σ) (flush:Flushes cap) :
    let op:=i+1;let p:=onlineReplay k cap σ i;let s:=p.1
    let A:=liveScript k σ op;let B:=backgroundScript k σ op;let C:=liveScript k σ (op+1);let D:=backgroundScript k σ (op+1)
    let T:=s.frozen.view;let ar:=releasedEdit (some o);let logs:=s.logRev.reverse++ar
    let n:=TextScan.nextLength s.textLength o;let size:=max n (2^k);let q:=phaseLength s.baseSize
    let z:=s.queue.next (snapshotJobs k T) (s.quota cap) ar
    s.baseSize=max T.length (2^k) ∧ s.baseLength=T.length ∧ s.baseSize+(s.baseSize-s.baseLength)=snapshotJobs k T ∧
    2 ≤ s.baseSize ∧ 2 ≤ size ∧ s.baseSize ≤ maxLen k σ ∧ size ≤ maxLen k σ ∧
    n=(logs.foldl (fun t o=>o.apply t) T).length ∧ logs=(ar++s.logRev).reverse ∧
    n=(textAt σ op).length ∧ size=prefixSize k σ op ∧
    s.age<q ∧ logs.length ≤ s.age+1 ∧ s.baseSize ≤ size+q ∧
    (s.switches=false → C.start=A.start ∧ C.tag=A.tag ∧ D.start=B.start ∧ D.tag=B.tag) ∧
    (s.switches=true → s.age+1=q ∧ z.edits=[] ∧ C.start=B.start ∧ C.tag=B.tag ∧ D.start=op ∧ D.tag=op+1) :=by
  intro op p s A B C D T ar logs n size q z
  let g:=p.2;let hold:=(phaseStarts k σ i).1;let base:=(phaseStarts k σ i).2
  have law:ControllerMatches k σ cap i hold base s g:=(online_fifo_controller k cap σ (flush k hk σ valid) i (List.getElem?_eq_some_iff.mp got).choose.le).1
  have started:base ≤ i:=law.started
  have atI:i<σ.length:=(List.getElem?_eq_some_iff.mp got).choose
  have pair:phaseStarts k σ i=(hold,base):=(Prod.eta _).symm
  have fsize:s.baseSize=max T.length (2^k):=by change s.baseSize=max s.frozen.view.length _;rw [law.frozen];exact law.baseSize
  have len:s.baseLength=T.length:=by rw [law.baseLength];exact congrArg List.length law.frozen.symm
  have work:s.baseSize+(s.baseSize-s.baseLength)=snapshotJobs k T:=by change _=max T.length (2^k)+(max T.length (2^k)-T.length);rw [fsize,len]
  have next:n=(textAt σ op).length:=by change TextScan.nextLength s.textLength o=(textAt σ (i+1)).length;rw [law.textLength,textNext got,nextLen]
  have smin:2 ≤ 2^k:=by simpa using Nat.pow_le_pow_right (by decide:1 ≤ 2) hk
  have leftFit:s.baseSize ≤ maxLen k σ:=law.baseSize ▸ boundSize k σ base (by omega)
  have sizeEq:size=prefixSize k σ op:=by change max n _=max _ _;rw [next]
  have rightFit:size ≤ maxLen k σ:=sizeEq ▸ boundSize k σ op (by omega)
  have rev:logs=(ar++s.logRev).reverse:=by simp [logs,ar];cases o <;>rfl
  have payload:logs.foldl (fun t o=>o.apply t) T=textAt σ op:=by rw [rev,logPush,law.logMeaning,textNext got]
  have drift (v:List ℕ) (xs:List Op):v.length ≤ (xs.foldl (fun t o=>o.apply t) v).length+xs.length:=by
    induction xs generalizing v with
    | nil=>simp
    | cons o os ih=>
      have step:v.length ≤ (o.apply v).length+1:=by
        rw [←nextLen];cases o with
        | ins i a=>simp [TextScan.nextLength];omega
        | del i=>simp [TextScan.nextLength];split <;>omega
        | qry _ _=>simp [TextScan.nextLength]
      simp only [List.foldl_cons,List.length_cons];have small:=ih (o.apply v);omega
  have dif:=drift T logs;rw [payload,←next] at dif
  have when:s.age<q:=by rw [law.age];change i-base<phaseLength s.baseSize;rw [law.baseSize];exact law.beforeEnd
  have a:(s.logRev.reverse++ar).length ≤ s.age+1:=by have z:s.logRev.length ≤ s.age:=(controllerEdits k cap σ i).1;have h:ar.length ≤ 1:=(releasedClean o).1;simp;omega
  have old:s.baseSize ≤ size+q:=by have t:n ≤ size:=le_max_left _ _;have t':2^k ≤ size:=le_max_right _ _;change logs.length ≤ s.age+1 at a;rw [fsize];omega
  have sPath:s.switches=decide (base+phaseLength (prefixSize k σ base) ≤ op):=by
    simp only [ReplayController.switches,law.age,law.baseSize];congr 1;apply propext;dsimp only [op];omega
  have sub:op-1=i:=by dsimp only [op];omega
  have opGood:op≠0:=by dsimp only [op];omega
  refine ⟨fsize,len,work,fsize ▸ (smin.trans (le_max_right _ _)),smin.trans (le_max_right _ _),leftFit,rightFit,
    (congrArg List.length payload).symm ▸ next,rev,next,sizeEq,when,a,old,?_,?_⟩
  · intro steady
    have no:¬base+phaseLength (prefixSize k σ base) ≤ op:=by rw [sPath] at steady;exact of_decide_eq_false steady
    have ns:phaseStarts k σ op=(hold,base):=by change phaseStarts k σ (i+1)=_;simp only [phaseStarts,pair];exact if_neg no
    simp only [A,B,C,D,liveScript,backgroundScript,Nat.add_sub_cancel,ns,sub,pair,true_and]
  · intro swap
    have due:base+phaseLength (prefixSize k σ base) ≤ op:=by rw [sPath] at swap;exact of_decide_eq_true swap
    have mark:phaseStarts k σ op=(base,op):=by change phaseStarts k σ (i+1)=_;simp only [phaseStarts,pair];exact if_pos due
    have elapsed:s.age+1=q:=by rw [ReplayController.switches] at swap;have high:phaseLength s.baseSize ≤ s.age+1:=of_decide_eq_true swap;omega
    have prev:base+(i-base)=i:=by omega
    have left:(i-base)+1=q:=law.age ▸ elapsed
    have sQ:s.quota cap=phaseService k σ base cap (i-base):=by simp only [ReplayController.quota,phaseService,law.baseSize,law.age]
    have moduleQ:deferredQueue k σ base cap q=z:=by
      rw [←left,deferredQueue,prev,got,←law.queue,←law.frozen,←sQ]
    have ordinary:phaseLength (prefixSize k σ base)=q:=by rw [←law.baseSize]
    have flushed:=flush k hk σ valid base (by omega)
    change replayQueues k σ base cap (phaseLength (prefixSize k σ base))=(_,[]) at flushed
    rw [ordinary] at flushed
    have spill:=(deferred_fifo_rounds k σ base cap q).2.2.1
    rw [moduleQ,flushed] at spill
    have zero:z.edits=[]:=(List.append_eq_nil_iff.mp spill.symm).2
    refine ⟨elapsed,zero,?_,?_,?_,?_⟩ <;>simp only [B,C,D,liveScript,backgroundScript,Nat.add_sub_cancel,mark,sub,pair,if_neg opGood]

private theorem sweepEnd (linked:LinkedProgramSpec) (rel:BankRegLinkSpec) (ret:RetirementBankSpec) (clock:PhaseClockSpec)
    (R:Program) (cap slice k:ℕ) (σ:List Op) (o:Op) (s:ReplayController) (g:ReplayGhost) (A B:ReplayScript) {w:ℕ}
    (ω v:ℕ→BitVec w) (seen:ℕ→ℕ→ℕ) (u:BankConfig w) (distinct:s.roles.distinct) :
    let L:=program R cap slice;let loc:=address R cap slice;let m:=retiredCells L ω k σ B.start;let q:=phaseLength s.baseSize
    let size:=max (TextScan.nextLength s.textLength o) (2^k)
    u.cpu.pc=loc .sweep → u.cpu.input=[] → Held R cap slice k σ ω v o s g A B seen u → NativeClockHeader u s →
    (bankKeys u s.roles.retired.val).card=m-sweptSlots m q s.age → m+1<2^(w-1) → 2*(s.age+1)+8<2^(w-1) →
    s.baseSize+8<2^(w-1) → size+8<2^(w-1) →
    ∃ t,let d:=bankRun L ω u t
      d.cpu.pc=(if s.switches then loc .rotate else loc .waitInput) ∧ d.cpu.input=[] ∧ d.cpu.coinPos=u.cpu.coinPos ∧
      Held R cap slice k σ ω v o s g A B seen d ∧ NativeClockHeader d (s.advance k cap o) ∧
      (bankKeys d s.roles.retired.val).card=m-sweptSlots m q (s.age+1):=by
  intro L loc m q size pc inp held hdr old mf af sf nf
  have fix:=held.fixed
  obtain ⟨t,_,ep,next,_,count,_,banks,regs,empty,out,coin,_⟩:=native_fifo_sweep_and_clock linked rel ret clock R cap slice w ω u s k o m q s.age pc hdr held.sweep
    (fix 5 0 (by simp [phaseFixed])) (fix 4 1 (by simp [phaseFixed])) (fix 51 0 (by simp [phaseFixed])) (fix 52 1 (by simp [phaseFixed])) old
    (fix 34 (2^k) (by simp [phaseFixed])) held.newLength (fix 36 1 (by simp [phaseFixed])) (fix 37 0 (by simp [phaseFixed])) (fix 38 cap (by simp [phaseFixed]))
    (fix 45 7 (by simp [phaseFixed])) (fix 46 8 (by simp [phaseFixed])) mf af sf nf
  let d:=bankRun L ω u t
  let rt:=s.roles.retired
  have keep (r n:ℕ) (h:(r,n)∈phaseFixed k cap slice w):d.cpu.mem r=BitVec.ofNat w n:=by
    apply (regs r _).trans (fix r n h)
    simp [phaseFixed] at h;rcases h with h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h <;>rcases h with ⟨rfl,_⟩ <;>decide
  obtain ⟨worker,hs,launch,curr⟩:=held.worker
  have hist:worker.AtAge R s.baseSize (s.age+1) s.frozen (s.logRev.reverse++releasedEdit (some o)) d:=by
    apply workerFrame R worker _ _ _ _ u d curr
    · intro r hr;exact regs _ (by simp at hr ⊢;omega)
    · intro j _;have high:128 ≤ workerMarks R:=by simp [workerMarks]
      exact regs (workerMarks R+j) (by simp;omega)
    · exact banks snapshotBank (by change 3≠rt.val;omega)
  have bystander (b:Fin 3) (neq:b≠rt) (a:ℕ) : d.cells (b.val,a)=u.cells (b.val,a):=banks b.val (fun h=>neq (Fin.ext h)) a
  have init':InitializerAt R k s.baseSize slice (s.age+1) (laneWords B.tag v) s.roles.background B.tag seen (g.background++s.issue k cap o) d:=by
    apply initFrame R _ _ _ _ _ _ _ _ _ u d held.init
    · intro r hr;exact regs _ (by simp at hr ⊢;omega)
    · intro j _;have high:128 ≤ sourceMarks R s.roles.background:=by simp [sourceMarks]
      exact regs (sourceMarks R s.roles.background+j) (by simp;omega)
    · exact bystander _ distinct.2.1
    · exact congrArg (fun r=>seen r B.tag) coin
  obtain ⟨y,atY,cl,ly⟩:=held.live
  have live':LaneBank R s.roles.live seen A.tag d y:=by
    refine ⟨?_,fun a=>(bystander _ distinct.2.2.symm a).trans (ly.2.1 a),(congrArg (fun r=>seen r A.tag) coin).trans ly.2.2⟩
    intro j hj;have high:128 ≤ sourceMarks R s.roles.live:=by simp [sourceMarks]
    exact (regs (sourceMarks R s.roles.live+j) (by simp;omega)).trans (ly.1 j hj)
  have qword (a:ℕ):queueRead d.cells queueBank a=queueRead u.cells queueBank a:=by
    unfold queueRead;change (⟨d.cells (4,a),d.cells (5,a),d.cells (6,a)⟩:QueueSlot w)=_
    rw [banks 4 (by omega),banks 5 (by omega),banks 6 (by omega)]
  obtain ⟨head,hlen,headReg,tailReg,cur,lim,queue⟩:=held.queue
  exact ⟨t,ep,empty.trans inp,coin,⟨keep,(regs _ (by decide)).trans held.length,(regs _ (by decide)).trans held.newLength,(regs _ (by decide)).trans held.openCount,
    (regs _ (by decide)).trans held.frozenCount,(regs _ (by decide)).trans held.base,⟨worker,hs,launch,hist⟩,init',⟨y,atY,cl,live'⟩,
    ⟨head,hlen,(regs _ (by decide)).trans headReg,(regs _ (by decide)).trans tailReg,(regs _ (by decide)).trans cur,(regs _ (by decide)).trans lim,fun a=>(qword a).trans (queue a)⟩,
    (regs _ (by decide)).trans held.sweep,fun b hb a=>(banks b (by omega) a).trans (held.beyond b hb a)⟩,next,count⟩

private structure PhaseState {w} (cst:ℝ) (e:ℕ) (K:ℝ) (R:Program) (cap slice k:ℕ) (σ:List Op) (v:ℕ→BitVec w)
    (liveSize liveID backID m b:ℕ) (seen:ℕ→ℕ→ℕ) (s:ReplayController) (g:ReplayGhost) (c:BankConfig w) : Prop where
  pc : c.cpu.pc=address R cap slice .waitInput
  empty : c.cpu.input=[]
  fixed : ∀r n,(r,n)∈phaseFixed k cap slice w → c.cpu.mem r=BitVec.ofNat w n
  header : NativeClockHeader c s
  length : c.cpu.mem 3=BitVec.ofNat w s.textLength
  base : c.cpu.mem Reg.baseLength=BitVec.ofNat w s.baseLength
  openCount : c.cpu.mem Reg.openCount=BitVec.ofNat w s.logRev.length
  frozenCount : c.cpu.mem Reg.frozenCount=BitVec.ofNat w s.frozen.logRev.length
  cursor : c.cpu.mem Reg.snapCursor=BitVec.ofNat w s.queue.cursor
  limit : c.cpu.mem Reg.snapLimit=BitVec.ofNat w (2*s.baseSize-s.baseLength)
  worker : ∃h:History w,h.previousScale=liveSize ∧ h.Launch k σ s.frozen s.baseSize ∧ h.AtAge R s.baseSize s.age s.frozen s.logRev.reverse c
  init : InitializerAt R k s.baseSize slice s.age (laneWords backID v) s.roles.background backID seen g.background c
  live : ∃x,stateAt R (laneWords liveID v) [k,liveSize] (g.live.map Op.words) g.live.length=some x ∧ IsCompleted R x ∧ LaneBank R s.roles.live seen liveID c x
  queue : ∃head,head+s.queue.edits.length=s.logRev.length ∧ c.cpu.mem Reg.head=BitVec.ofNat w head ∧ c.cpu.mem Reg.tail=BitVec.ofNat w (head+s.queue.edits.length) ∧
    ∀a,queueRead c.cells queueBank a=if head ≤ a then ((s.queue.edits.map (ServiceBatch.slot w))[a-head]?).getD default else default
  sweep : c.cpu.mem Reg.sweepQuota=BitVec.ofNat w (sweepQuota m (phaseLength s.baseSize))
  retired : (bankKeys c s.roles.retired.val).card=m-sweptSlots m (phaseLength s.baseSize) s.age
  room : m+1<2^(w-1)
  measured : (m:ℝ) ≤ K*b*scaleWork cst e k b
  beyond : ∀b>6,∀a,c.cells (b,a)=0

private theorem packState {w} (cst:ℝ) (e:ℕ) (K:ℝ) (R:Program) (cap slice k:ℕ) (σ:List Op) (last i:ℕ) (ω v:ℕ→BitVec w) (c:BankConfig w) :
    let A:=liveScript k σ (i+1);let B:=backgroundScript k σ (i+1);let p:=onlineReplay k cap σ i
    let m:=retiredCells (program R cap slice) ω k σ B.start;let b:=retiringScale k σ B.start
    let seen:=fun r=>(virtualLanes (oracle R cap slice k σ last w) (initialCursor w k) v r).seen
    p.1.baseSize=prefixSize k σ B.start →
    PhaseState cst e K R cap slice k σ v (prefixSize k σ A.start) A.tag B.tag m b seen p.1 p.2 c → PhysicalBoundary cst e K R cap slice k σ last i ω v c:=by
  intro A B p m b seen size st
  let s:=p.1;let g:=p.2;let η:=laneWords B.tag v;let scale:=prefixSize k σ B.start
  let file:={c with cpu:={c.cpu with mem:=fun j=>c.cpu.mem (Reg.queueBase+j)}}
  obtain ⟨head,hlen,headReg,tailReg,qword⟩:=st.queue
  have eq:ServiceBatch.slot w=editSlot w:=by funext o;cases o <;>rfl
  have fifo:QueuePhysical file queueBank head (s.queue.edits.map (editSlot w)):=by
    refine ⟨headReg,?_,st.fixed 66 1 (by simp [phaseFixed]),st.fixed 67 0 (by simp [phaseFixed]),?_⟩
    · change c.cpu.mem Reg.tail=BitVec.ofNat w (head+(s.queue.edits.map (editSlot w)).length);simpa only [List.length_map] using tailReg
    · intro a;rw [←eq];exact qword a
  refine ⟨?_,st.fixed,st.worker,st.init,st.frozenCount,st.limit,⟨head,hlen,fifo⟩,st.sweep,st.retired,st.room,st.measured,st.beyond⟩
  refine ⟨st.pc,st.empty,st.fixed 81 0 (by simp [phaseFixed]),st.fixed 4 1 (by simp [phaseFixed]),st.fixed 5 0 (by simp [phaseFixed]),st.fixed 84 2 (by simp [phaseFixed]),
    st.header,st.length,st.base,st.openCount,st.cursor,⟨head,fifo⟩,st.live,?_⟩
  have phase:=st.init
  change InitializerAt R k s.baseSize slice s.age η s.roles.background B.tag seen g.background c at phase
  change s.baseSize=scale at size
  rw [size] at phase
  rcases phase with ⟨flag,_,no,_,bank,inputs,saved⟩|⟨flag,_,_,_,_,x,atX,cl,bank⟩
  · exact Or.inl ⟨flag,no,s.age*slice,bank,inputs,saved.2.1,saved.2.2⟩
  · exact Or.inr ⟨flag,x,atX,cl,bank⟩

private theorem regularPhase {w} (cst:ℝ) (e:ℕ) (K:ℝ) (R:Program) (cap slice k:ℕ) (hk:1 ≤ k) (σ:List Op) (valid:ValidSeq σ) (flush:Flushes cap)
    (last i:ℕ) (ω v:ℕ→BitVec w) (o:Op) (got:σ[i]?=some o) (d:BankConfig w) :
    let op:=i+1;let p:=onlineReplay k cap σ i;let g:=p.2;let s:=p.1;let A:=liveScript k σ op;let B:=backgroundScript k σ op
    let m:=retiredCells (program R cap slice) ω k σ B.start;let b:=retiringScale k σ B.start
    let seen:=fun r=>(virtualLanes (oracle R cap slice k σ last w) (initialCursor w k) v r).seen
    s.switches=false → d.cpu.pc=address R cap slice .waitInput → d.cpu.input=[] → Held R cap slice k σ ω v o s g A B seen d →
    NativeClockHeader d (s.advance k cap o) → (bankKeys d s.roles.retired.val).card=m-sweptSlots m (phaseLength s.baseSize) (s.age+1) →
    m+1<2^(w-1) → (m:ℝ) ≤ K*b*scaleWork cst e k b → PhysicalBoundary cst e K R cap slice k σ last op ω v d:=by
  intro op p g s A B m b seen same pc inp held hdr rt mf measure
  let C:=liveScript k σ (op+1);let D:=backgroundScript k σ (op+1)
  let ar:=releasedEdit (some o);let logs:=s.logRev.reverse++ar;let pending:=s.queue.next (snapshotJobs k s.frozen.view) (s.quota cap) ar
  let n:=TextScan.nextLength s.textLength o
  let ns:ReplayController:={s with textLength:=n,age:=s.age+1,logRev:=ar++s.logRev,queue:=pending}
  let ng:ReplayGhost:=⟨g.live++[o],g.background++s.issue k cap o⟩
  obtain ⟨sizeShape,baseShape,job,_,_,_,_,_,rev,_,_,_,_,_,keep,_⟩:=moments k cap σ i o got hk valid flush
  obtain ⟨cStart,cId,dStart,dId⟩:=keep same
  have work:s.baseSize+(s.baseSize-s.baseLength)=snapshotJobs k s.frozen.view:=job
  have state:s.advance k cap o=ns:=by simp only [ReplayController.advance,same,Bool.false_eq_true,if_false,work];rfl
  have stage:onlineReplay k cap σ op=(ns,ng):=by
    rw [advances k cap σ i o got];change (s.advance k cap o,if s.switches then _ else _)=(ns,ng)
    rw [state,same];rfl
  obtain ⟨head,hlen,headReg,tailReg,cur,lim,queue⟩:=held.queue
  have count:(ar++s.logRev).length=logs.length:=by simp [logs,Nat.add_comm]
  have ctor:PhaseState cst e K R cap slice k σ v (prefixSize k σ A.start) A.tag B.tag m b seen ns ng d:=by
    refine ⟨pc,inp,held.fixed,state ▸ hdr,held.length,baseShape.symm ▸ held.base,?_,held.frozenCount,cur,?_,?_,held.init,held.live,?_,held.sweep,rt,mf,measure,held.beyond⟩
    · change d.cpu.mem Reg.openCount=BitVec.ofNat w (ar++s.logRev).length;rw [count];exact held.openCount
    · have h:s.baseLength ≤ s.baseSize:=by rw [baseShape,sizeShape];exact le_max_left _ _
      have j:snapshotJobs k s.frozen.view=2*s.baseSize-s.baseLength:=by omega
      change d.cpu.mem Reg.snapLimit=BitVec.ofNat w (2*s.baseSize-s.baseLength);exact j ▸ lim
    · change ∃h:History w,h.previousScale=prefixSize k σ A.start ∧ h.Launch k σ s.frozen s.baseSize ∧ h.AtAge R s.baseSize (s.age+1) s.frozen (ar++s.logRev).reverse d
      change logs=(ar++s.logRev).reverse at rev;rw [←rev];exact held.worker
    · refine ⟨head,?_,headReg,tailReg,queue⟩
      change head+pending.edits.length=(ar++s.logRev).length;rw [count];exact hlen
  have ret:=online_fifo_controller k cap σ (flush k hk σ valid) op (List.getElem?_eq_some_iff.mp got).choose
  apply packState cst e K R cap slice k σ last op ω v d ret.1.baseSize
  change PhaseState cst e K R cap slice k σ v (prefixSize k σ C.start) C.tag D.tag (retiredCells (program R cap slice) ω k σ D.start) (retiringScale k σ D.start) seen (onlineReplay k cap σ op).1 (onlineReplay k cap σ op).2 d
  change C.start=A.start at cStart;change C.tag=A.tag at cId;change D.start=B.start at dStart;change D.tag=B.tag at dId
  rw [cStart,cId,dStart,dId,stage];exact ctor

private theorem freedAll (m q:ℕ) (positive:0<q):sweptSlots m q q=m:=by
  apply min_eq_left
  have rem:=Nat.mod_lt m positive;have total:=Nat.mod_add_div m q
  unfold sweepQuota;rw [Nat.mul_add,Nat.mul_one];omega

private theorem rotatedPhase {w} (cst:ℝ) (e:ℕ) (K:ℝ) (R:Program) (cap slice k:ℕ) (hk:1 ≤ k) (σ:List Op) (valid:ValidSeq σ) (flush:Flushes cap)
    (last i:ℕ) (ω v:ℕ→BitVec w) (o:Op) (got:σ[i]?=some o) (x:BankConfig w)
    (linked:LinkedProgramSpec) (worker:FrozenSnapshotSpec) (wide:(64+cap+slice)*widthReq k σ ≤ w) :
    let op:=i+1;let p:=onlineReplay k cap σ i;let g:=p.2;let s:=p.1;let A:=liveScript k σ op;let B:=backgroundScript k σ op
    let L:=program R cap slice;let m:=retiredCells L ω k σ B.start;let b:=prefixSize k σ A.start;let measure:=(bankKeys x s.roles.live.val).card
    let seen:=fun r=>(virtualLanes (oracle R cap slice k σ last w) (initialCursor w k) v r).seen
    s.switches=true → x.cpu.pc=address R cap slice .rotate → x.cpu.input=[] → Held R cap slice k σ ω v o s g A B seen x →
    NativeClockHeader x (s.advance k cap o) → (bankKeys x s.roles.retired.val).card=m-sweptSlots m (phaseLength s.baseSize) (s.age+1) →
    measure+1<2^(w-1) → (measure:ℝ) ≤ K*b*scaleWork cst e k b → seen x.cpu.coinPos (op+1)=0 →
    (∀n,BankCompleted L (bankRun L ω x n) → boundaryState L ω k σ op=some (bankRun L ω x n)) →
    ∃n,BankCompleted L (bankRun L ω x n) ∧ PhysicalBoundary cst e K R cap slice k σ last op ω v (bankRun L ω x n):=by
  intro op p g s A B L m b measure seen sw pc inp held hdr old mf priced unused returned
  let C:=liveScript k σ (op+1);let D:=backgroundScript k σ (op+1)
  let ar:=releasedEdit (some o);let logs:=s.logRev.reverse++ar;let T:=s.frozen.view;let pending:=s.queue.next (snapshotJobs k T) (s.quota cap) ar
  let n:=TextScan.nextLength s.textLength o;let size:=max n (2^k);let q:=phaseLength s.baseSize
  let fresh:=s.roles.retired;let retired:=s.roles.live;let live:=s.roles.background
  let f:FrozenTask:=⟨T,ar++s.logRev⟩
  let ns:ReplayController:=⟨s.roles.rotate,f,size,n,n,0,⟨0,[]⟩,[]⟩
  let ng:ReplayGhost:=⟨g.background++s.issue k cap o,[]⟩
  have law:=(online_fifo_controller k cap σ (flush k hk σ valid) i (List.getElem?_eq_some_iff.mp got).choose.le).1
  obtain ⟨shape,oldLen,_,oldMin,newMin,oldFits,newFits,payload,reverse,now,sizeNow,age,logLength,drift,_,flip⟩:=moments k cap σ i o got hk valid flush
  obtain ⟨elapsed,clear,cStart,cId,dStart,dId⟩:=flip sw
  change logs=(ar++s.logRev).reverse at reverse
  change n=(logs.foldl (fun u o=>o.apply u) T).length at payload
  change s.age<q at age;change s.age+1=q at elapsed
  change s.baseSize ≤ size+q at drift
  change logs.length ≤ s.age+1 at logLength
  change pending.edits=[] at clear
  change C.start=B.start at cStart;change C.tag=B.tag at cId;change D.start=op at dStart;change D.tag=op+1 at dId
  have scale:s.baseSize=prefixSize k σ B.start:=law.baseSize
  have child:s.advance k cap o=ns:=by simp [ReplayController.advance,sw,ns,f,ar,T,n,size]
  have atNext:onlineReplay k cap σ op=(ns,ng):=by rw [advances k cap σ i o got];change (s.advance k cap o,if s.switches then _ else _)=(ns,ng);rw [child,sw];rfl
  change NativeClockHeader x (s.advance k cap o) at hdr
  rw [child] at hdr
  have hroom:=roundRoom cap slice k w σ wide
  obtain ⟨wreq,wraw,big,sign,full⟩:=hroom
  have mFits:measure<2^w:=by have high:2^(w-1) ≤ 2^w:=Nat.pow_le_pow_right (by decide) (by omega);omega
  have newQ:phaseLength size<2^w:=by have high:size ≤ maxLen k σ:=newFits;unfold phaseLength;omega
  have powA:2^Nat.clog 2 logs.length<2^(w-1):=by have :=ceiling logs.length;have fit:s.baseSize ≤ maxLen k σ:=oldFits;change s.age<(s.baseSize+7)/8 at age;omega
  have powS:2^Nat.clog 2 size<2^(w-1):=by have :=ceiling size;have fit:size ≤ maxLen k σ:=newFits;omega
  have oldGone:(bankKeys x fresh.val).card=0:=by change (bankKeys x fresh.val).card=m-sweptSlots m q (s.age+1) at old;rw [elapsed,freedAll m q (by omega),Nat.sub_self] at old;exact old
  have blank (j:ℕ):x.cells (fresh.val,j)=0:=by
    by_contra active
    have mem: j∈bankKeys x fresh.val:=(key x).2 active
    have none:bankKeys x fresh.val=∅:=Finset.card_eq_zero.mp oldGone
    rw [none] at mem;exact Finset.notMem_empty j mem
  obtain ⟨h,_,launch,current⟩:=held.worker
  let a:=physical w h.swapped
  have nowDone:History.first s.baseSize ≤ s.age+1:=by unfold History.first;change (q+1)/2 ≤ s.age+1;omega
  have spent:h.spent s.baseSize (s.age+1)=h.total:=by simp [History.spent,History.remaining,PhaseSlicing.remaining,nowDone]
  have sem:s.frozen.view=s.frozen.logRev.reverse.foldl (fun t o=>o.apply t) s.frozen.base:=(materialize_phase_edit_log s.frozen.base s.frozen.logRev.reverse).1
  have replay:=native_fifo_materialized_snapshot_at_rotation worker k w σ wreq h.swapped h.previousScale s.baseSize s.frozen.base s.frozen.logRev.reverse [] logs
    launch.scaleMin launch.drift launch.base (by simpa using launch.arrivals) launch.previousFit (fun _=>0) h.origin x (h.spent s.baseSize (s.age+1)) launch.seed launch.frozen
    (by rw [←sem];exact launch.clear) launch.confined (by rw [spent];exact launch.completed) current.bank (by rw [←sem];exact current.log)
  have built:Rebuilt a (workerView x 0) T:=by change Rebuilt _ _ s.frozen.view;rw [sem];exact replay.1
  have en:n ≤ size:=le_max_left _ _
  have fix:=held.fixed
  obtain ⟨j,_,ep,dataIn,stdout,coins,rotation,peak,pfx,stop⟩:=native_fifo_rotates_snapshot_and_retirement linked R cap slice w ω x h.swapped T logs size fresh retired (by omega) pc
    (fix 4 1 (by simp [phaseFixed])) (fix 5 0 (by simp [phaseFixed])) (fix 84 2 (by simp [phaseFixed])) (fix 86 5 (by simp [phaseFixed])) (fix 87 7 (by simp [phaseFixed]))
    (fix 114 131072 (by simp [phaseFixed])) hdr.2.2.2.2.2 hdr.2.1 (payload ▸ held.length) hdr.2.2.2.1 hdr.2.2.2.2.1 held.openCount current.pointers
    (payload ▸ en) newQ mFits powA powS built current.log replay.2.2.2 blank
  let d:=bankRun L ω x j
  have blocked:BankCompleted L d:=stop.mpr inp
  have reached:boundaryState L ω k σ op=some d:=returned j blocked
  obtain ⟨pointers,seed,frozen,openLog,confined,banks,_,bankSets,rCount,emptyBank,_,workMarks,newMarks,low,high,fCount,oCount,workQ,sweepQ,baseLen,cursor,limit,head,tail,workerZero,initZero,_,tagReg,sizeReg,_,pendingReg⟩:=rotation
  have nextLayout:a.rotate=physical w (!h.swapped):=by cases hs:h.swapped <;>simp [a,physical,Layout.rotate,hs]
  have newRev:f.logRev.reverse=logs:=reverse.symm
  have newText:f.view=logs.foldl (fun t o=>o.apply t) T:=by have ev:=(materialize_phase_edit_log f.base f.logRev.reverse).1;change f.view=_ at ev;rw [newRev] at ev;exact ev
  have seed':Seed (physical w (!h.swapped)) (workerView d 0) f.base f.logRev.reverse:=by rw [←nextLayout,newRev];exact seed
  have frozen':Frozen (physical w (!h.swapped)) (workerView d 0) f.base f.logRev.reverse:=by rw [←nextLayout,newRev];exact frozen
  have open':EditArray (workerView d 0) (physical w (!h.swapped)).active (physical w (!h.swapped)).size f.view.length []:=by rw [←nextLayout,newText];exact openLog
  have logFit:f.logRev.length ≤ phaseLength s.baseSize:=by
    change (ar++s.logRev).length ≤ q
    have small:logs.length ≤ q:=by omega
    rwa [reverse,List.length_reverse] at small
  have textFit:f.base.length ≤ s.baseSize:=by change T.length ≤ s.baseSize;change s.baseSize=max T.length (2^k) at shape;rw [shape];exact le_max_left _ _
  obtain ⟨hw,_,hwScale,_,hwLaunch,hwNow⟩:=native_fifo_starts_snapshot_history worker R k w σ wreq (!h.swapped) s.baseSize size f newMin drift textFit logFit oldFits newFits d seed' frozen' open'
    (nextLayout ▸ confined) (nextLayout ▸ pointers) workQ workerZero workMarks
  have fixD (r n:ℕ) (member:(r,n)∈phaseFixed k cap slice w):d.cpu.mem r=BitVec.ofNat w n:=by
    apply (low r _ _).trans (fix r n member) <;>simp [phaseFixed] at member <;>
      rcases member with h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h <;>rcases h with ⟨rfl,_⟩ <;>decide
  have hdrD:NativeClockHeader d ns:=by
    obtain ⟨age,rounds,live,bg,ret,size⟩:=hdr
    exact ⟨(low _ (by decide) (by decide)).trans age,(low _ (by decide) (by decide)).trans rounds,
      (low _ (by decide) (by decide)).trans live,(low _ (by decide) (by decide)).trans bg,(low _ (by decide) (by decide)).trans ret,(low _ (by decide) (by decide)).trans size⟩
  have actual:retiredCells L ω k σ op=measure:=by
    unfold retiredCells;change (boundaryState L ω k σ op).elim 0 _=measure
    rw [reached];change (bankKeys d (d.cpu.mem Reg.retired).toNat).card=measure
    have word:d.cpu.mem Reg.retired=BitVec.ofNat w retired.val:=hdrD.2.2.2.2.1
    rw [word,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)];exact rCount
  have still:s.roles.background≠fresh:=law.distinct.2.1
  have promote:∃y,stateAt R (laneWords B.tag v) [k,s.baseSize] ((g.background++s.issue k cap o).map Op.words) (g.background++s.issue k cap o).length=some y ∧
      IsCompleted R y ∧ LaneBank R live seen B.tag d y:=by
    rcases held.init with ⟨_,early,_⟩|⟨_,_,_,_,_,y,src,cl,data⟩
    · exact (Nat.not_lt.mpr nowDone early).elim
    · refine ⟨y,src,cl,?_,fun a=>(banks live.val (by change live.val≠3;omega) a).trans (data.2.1 a),(congrArg (fun r=>seen r B.tag) coins).trans data.2.2⟩
      intro j hj
      have lowW:128 ≤ sourceMarks R live:=by simp [sourceMarks]
      have outside:¬inSpan (workerMarks R) seededSnapshot.length (sourceMarks R live+j):=by
        have lower:=sourceLow R live j hj;unfold inSpan;omega
      have free:¬inSpan (sourceMarks R fresh) R.length (sourceMarks R live+j):=by
        have part:=sourceRanges R live fresh still j hj;unfold inSpan;omega
      exact (high (sourceMarks R live+j) (by omega) outside free).trans (data.1 j hj)
  have freshSeen:seen d.cpu.coinPos (op+1)=0:=(congrArg (fun r=>seen r (op+1)) coins).trans unused
  have startLane:LaneBank R fresh seen (op+1) d (initConfig w [k,size]):=⟨newMarks,emptyBank,freshSeen⟩
  have initial:InitializerAt R k size slice 0 (laneWords (op+1) v) fresh (op+1) seen [] d:=by
    simp only [InitializerAt,Nat.zero_mul];left
    refine ⟨initZero,?_,True.intro,?_,startLane,by change 2 ≤ 2;decide,?_⟩
    · change 0<(phaseLength size+1)/2;unfold phaseLength;have ns:2 ≤ size:=newMin;omega
    · simp
    · change 2 ≤ 3 ∧ d.cpu.mem Reg.bgPending=2 ∧ _
      refine ⟨by decide,pendingReg,?_⟩;intro a ha;change a<2 at ha;interval_cases a
      · exact tagReg.trans (fix 80 k (by simp [phaseFixed]))
      · exact sizeReg
  obtain ⟨oldHead,_,_,_,_,_,oldQueue⟩:=held.queue
  have qClear (a:ℕ):queueRead x.cells queueBank a=default:=by
    have qword:=oldQueue a;change queueRead x.cells queueBank a=(if oldHead ≤ a then ((pending.edits.map (ServiceBatch.slot w))[a-oldHead]?).getD default else default) at qword
    simpa [clear] using qword
  have qNew (a:ℕ):queueRead d.cells queueBank a=default:=by
    rw [←qClear a];unfold queueRead;change (⟨d.cells (4,a),d.cells (5,a),d.cells (6,a)⟩:QueueSlot w)=_
    rw [banks 4 (by decide),banks 5 (by decide),banks 6 (by decide)]
  have assembled:PhaseState cst e K R cap slice k σ v s.baseSize B.tag (op+1) measure b seen ns ng d:=by
    refine ⟨ep,dataIn.trans inp,fixD,hdrD,(low _ (by decide) (by decide)).trans held.length,(by change d.cpu.mem Reg.baseLength=BitVec.ofNat w n;rw [payload];exact baseLen),oCount,?_,cursor,(by change d.cpu.mem Reg.snapLimit=BitVec.ofNat w (2*size-n);rw [payload];exact limit),
      ⟨hw,hwScale,hwLaunch,hwNow⟩,initial,promote,?_,sweepQ,?_,mf,priced,?_⟩
    · change d.cpu.mem Reg.frozenCount=BitVec.ofNat w f.logRev.length
      have same:logs.length=f.logRev.length:=by rw [←newRev,List.length_reverse]
      exact same ▸ fCount
    · refine ⟨0,rfl,head,tail,?_⟩;intro a;simpa [ns] using qNew a
    · change (bankKeys d retired.val).card=measure-sweptSlots measure (phaseLength size) 0
      simp only [sweptSlots,Nat.zero_mul,Nat.min_zero,Nat.sub_zero];exact rCount
    · intro b hi i;exact (banks b (by change b≠3;omega) i).trans (held.beyond b hi i)
  refine ⟨j,blocked,?_⟩
  have nextLaw:=(online_fifo_controller k cap σ (flush k hk σ valid) op (List.getElem?_eq_some_iff.mp got).choose).1
  apply packState cst e K R cap slice k σ last op ω v d nextLaw.baseSize
  change PhaseState cst e K R cap slice k σ v (prefixSize k σ C.start) C.tag D.tag (retiredCells L ω k σ D.start) (retiringScale k σ D.start) seen (onlineReplay k cap σ op).1 (onlineReplay k cap σ op).2 d
  rw [cStart,cId,dStart,dId,atNext,actual,←scale];exact assembled

theorem solution (cst : ℝ) (e cap : ℕ) (hc : 1<cst) (flush : Flushes cap) (linked : LinkedProgramSpec) (scan : OracleScanSpec) (source : StreamingJobStepSpec)
    (clock : PhaseClockSpec) (_queue : QueueBankKernelSpec) (frozen : FrozenSnapshotSpec) (sweep : RetirementBankSpec) : PhaseKernels cst e cap @FromService :=by
  intro K d R hK limit
  obtain ⟨cb,capBound⟩:=native_fifo_retired_lane_address_bound cst e hc K hK d 0 R limit
  let slice:=initialSteps K;let cw:=max cb (max (64+cap+slice) (2*d))
  refine ⟨cw,?_⟩
  intro k hk σ valid w fit last lastFit ω v paired
  have wide:(64+cap+slice)*widthReq k σ ≤ w:=(Nat.mul_le_mul_right _ (le_trans (le_max_left _ _) (le_max_right cb _))).trans fit
  have qfit:cb*widthReq k σ ≤ w:=(Nat.mul_le_mul_right _ (le_max_left cb _)).trans fit
  have adm:2*d*widthReq k σ ≤ w:=(Nat.mul_le_mul_right _ (le_trans (le_max_right _ _) (le_max_right cb _))).trans fit
  let L:=program R cap slice
  have engine:=banked_source_coroutine (banked_source_instruction_step banked_source_data_correct).1
  have jobs:=(bank_streaming_source_job engine).2
  obtain ⟨_,_,room,sg,_⟩:=roundRoom cap slice k w σ wide
  intro i hi prev reached boundary o got start before mid early data returning
  let op:=i+1;let p:=onlineReplay k cap σ i;let g:=p.2;let s:=p.1;let A:=liveScript k σ op;let B:=backgroundScript k σ op
  let m:=retiredCells L ω k σ B.start;let b:=retiringScale k σ B.start;let q:=phaseLength s.baseSize
  let seen:=fun r=>(virtualLanes (oracle R cap slice k σ last w) (initialCursor w k) v r).seen
  change bankStateFrom L ω (bankComplete L ω (bankInit w [k])) ((σ.map Op.words).take i)=some prev at reached
  have gotWords:(σ.map Op.words)[i]?=some o.words:=by simp [List.getElem?_map,got]
  have entered:bankStart L ω [k] (σ.map Op.words) op=some start:=by simp [bankStart,op,reached,gotWords,start]
  have rb:∃t,(hostTick L (σ.map Op.words) last ω)^[t] (initialCursor w k)=⟨op,start⟩:=
    (native_fifo_host_input_timeline L ω [k] (σ.map Op.words) last (by simpa using lastFit)).2.1 op (by omega) start entered
  have rmid:∃t,(hostTick L (σ.map Op.words) last ω)^[t] (initialCursor w k)=⟨op,mid⟩:=by
    obtain ⟨t,here⟩:=rb
    refine ⟨before+t,?_⟩;rw [Function.iterate_add_apply,here,hostUntil L ω (σ.map Op.words) last op start before (fun j hj=>early j hj.le)]
  obtain ⟨a,uPC,uInp,ru,held,header,old⟩:=toRetirement source jobs linked scan R cap slice k d flush hk σ valid last i o got (by omega) adm ω v mid cst e K limit paired rmid data returning
  let u:=bankRun L ω mid a
  obtain ⟨_,_,_,_,_,_,_,_,_,mfit,mprice,_⟩:=boundary
  change m+1<2^(w-1) at mfit
  change (m:ℝ) ≤ K*b*scaleWork cst e k b at mprice
  have law:=online_fifo_controller k cap σ (flush k hk σ valid) i (List.getElem?_eq_some_iff.mp got).choose.le
  obtain ⟨_,_,_,_,_,oldFits,newFits,_,_,_,_,age,_⟩:=moments k cap σ i o got hk valid flush
  change s.age<phaseLength s.baseSize at age
  change s.baseSize ≤ maxLen k σ at oldFits
  change max (TextScan.nextLength s.textLength o) (2^k) ≤ maxLen k σ at newFits
  obtain ⟨btime,ep,inp,coin,curr,hdr,count⟩:=sweepEnd linked relocate_banked_registers sweep clock R cap slice k σ o s g A B ω v seen u law.1.distinct uPC uInp held header old mfit (by unfold phaseLength at age;omega) (by omega) (by omega)
  let x:=bankRun L ω u btime
  have path (j:ℕ):bankRun L ω mid (a+btime+j)=bankRun L ω x j:=by simp only [runAdd,u,x]
  have close (j:ℕ) (done:BankCompleted L (bankRun L ω x j)) : bankComplete L ω mid=some (bankRun L ω x j):=
    path j ▸ finalState L ω mid (a+btime+j) (path j ▸ done)
  have prefixState (j:ℕ) (done:BankCompleted L (bankRun L ω x j)) : boundaryState L ω k σ op=some (bankRun L ω x j):=by
    rw [stateSucc L ω k σ i o got];change boundaryState L ω k σ i=some prev at reached
    rw [reached,Option.bind_some];have join:bankRun L ω start (before+(a+btime+j))=bankRun L ω x j:=by rw [runAdd];exact path j
    exact join ▸ finalState L ω start _ (join ▸ done)
  cases eq:s.switches with
  | false=>
    have pc:x.cpu.pc=address R cap slice .waitInput:=by simpa only [eq,Bool.false_eq_true,if_false] using ep
    have read:L[address R cap slice .waitInput]?=some (.core (.read 16)):=((linked R cap slice).2 .waitInput) 0 (by change 0<13;decide)
    have done:BankCompleted L x:=⟨⟨16,pc ▸ read⟩,inp⟩
    exact ⟨x,close 0 done,regularPhase cst e K R cap slice k hk σ valid flush last i ω v o got x eq pc inp curr hdr count mfit mprice⟩
  | true=>
    have pc:x.cpu.pc=address R cap slice .rotate:=by simpa only [eq,if_true] using ep
    have admissible:ScriptAdmissible k σ d w i A:=(canonical_replay_scripts k σ valid d w op adm (by omega)).1
    have trace:g.live++[o]=A.history:=(law.2 o got).1
    obtain ⟨y,atY,_,live⟩:=curr.live
    change stateAt R (laneWords A.tag v) [k,prefixSize k σ A.start] ((g.live++[o]).map Op.words) (g.live++[o]).length=some y at atY
    rw [trace] at atY
    obtain ⟨sizePrice,addressFit⟩:=capBound k hk σ w i (by omega) qfit A admissible (laneWords A.tag v) A.history.length le_rfl y atY x s.roles.live seen live
    have fresh:seen x.cpu.coinPos (op+1)=0:=by
      obtain ⟨r,reachedU⟩:=ru
      have un:=native_fifo_unallocated_lane_is_fresh scan R cap slice k σ last w ω v paired r (op+1)
      change (hostTick L (σ.map Op.words) last ω)^[r] (initialCursor w k)=⟨op,u⟩ at reachedU
      rw [reachedU] at un
      exact (congrArg (fun r=>seen r (op+1)) coin).trans (un (by dsimp only [op];omega))
    obtain ⟨j,done,physical⟩:=rotatedPhase cst e K R cap slice k hk σ valid flush last i ω v o got x linked frozen wide eq pc inp curr hdr count (by simpa using addressFit) sizePrice fresh prefixState
    exact ⟨_,close j done,physical⟩
