-- Prove2me | solution 1 for DynApproxIdx.Main.native_fifo_charged_service_to_next_input
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-09T20:33:49.837481+00:00
-- url     : https://prove2.me/submissions/ffec6641-40f8-4509-939d-f578cca58438

import Theorems.hex_b7.hex_a5.Thm_DynApproxIdx_Main_native_fifo_charged_service_from_boundary
import Theorems.hex_05.hex_7b.Thm_DynApproxIdx_Main_native_fifo_service_boundary_footprint
import Theorems.hex_40.hex_44.Thm_DynApproxIdx_Main_native_fifo_sweep_to_external_read
import Theorems.hex_0e.hex_fc.Thm_DynApproxIdx_Main_online_fifo_controller
open DynBrooks DynApproxIdx.Main DynApproxIdx.Main.NativeFIFO DynApproxIdx.Main.NativeFIFO.SnapshotArenas
set_option maxHeartbeats 1500000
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
private theorem max_test (xs : List ℕ) (a b : ℕ) :
    xs.foldl max a ≤ b ↔ a ≤ b ∧ ∀ x ∈ xs, x ≤ b := by
  induction xs generalizing a with
  | nil => simp
  | cons x xs ih => simp [ih, and_assoc]

private theorem size_bound (k : ℕ) (σ : List Op) (i : ℕ) (hi : i ≤ σ.length) :
    prefixSize k σ i ≤ maxLen k σ := by
  have h := (max_test _ _ _).mp (show maxLen k σ ≤ maxLen k σ from le_rfl)
  exact max_le (h.2 _ (List.mem_map.mpr ⟨i, List.mem_range.mpr (by omega), rfl⟩)) h.1



private theorem ceiling (n:ℕ):2^Nat.clog 2 n≤2*n+1:=by
  by_cases small:n≤1
  · interval_cases n <;> decide
  · have high:=Nat.clog_pos (b:=2) (by decide) (show 1<n by omega)
    have lower:=Nat.pow_pred_clog_lt_self (b:=2) (by decide) (show 1<n by omega)
    generalize hn:Nat.clog 2 n=z at high lower ⊢
    cases z with
    | zero=>omega
    | succ z=>simp only [Nat.pred_succ,pow_succ] at lower ⊢;omega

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

private theorem finalState {w} (L:BankProgram) (ω:ℕ→BitVec w) (c:BankConfig w) (t:ℕ) (done:BankCompleted L (bankRun L ω c t)) :
    bankComplete L ω c=some (bankRun L ω c t):=by
  classical
  have fin:∃j,BankCompleted L (bankRun L ω c j):=⟨t,done⟩
  have head:=Nat.find_spec fin
  have le:=Nat.find_min' fin done
  obtain ⟨d,hd⟩:=Nat.exists_eq_add_of_le le
  unfold bankComplete;rw [dif_pos fin,hd,runAdd L ω c (Nat.find fin) d,bankFixed L ω _ (blockedStep _ _ _ head)]

private def needed:List ℕ:=[4,5,32,33,34,35,36,37,38,39,40,41,42,43,45,46,47,51,52,96,110]
private theorem sameCount {w} {c d:BankConfig w} {b:ℕ} (same:∀i,d.cells (b,i)=c.cells (b,i)) :
    (bankKeys d b).card=(bankKeys c b).card:=by
  congr 1;ext i; simp [bankKeys,Finset.mem_image,Prod.exists,Finsupp.mem_support_iff,same]
theorem solution (core:StreamingJobStepSpec) (jobs:StreamingJobRunSpec) (linked:LinkedProgramSpec) (scan:OracleScanSpec)
    (rel:BankRegLinkSpec) (retire:RetirementBankSpec) (clk:PhaseClockSpec) (R:Program) (cap slice k:ℕ) (flush:Flushes cap) (hk:1≤k) (σ:List Op) (valid:ValidSeq σ) (last i:ℕ)
    (o:Op) (got:σ[i]?=some o) {w:ℕ} (width:cap+2*maxLen k σ+20<2^(w-1)) (ω v:ℕ→BitVec w)
    (st c:BankConfig w) (before:ℕ) (K V S T:ℝ) :
    let op:=i+1;let L:=program R cap slice;let loc:=address R cap slice;let A:=liveScript k σ op;let B:=backgroundScript k σ op
    let init:=initialCursor w k
    let reach:=fun d:BankConfig w=>∃r,(hostTick L (σ.map Op.words) last ω)^[r] init=⟨op,d⟩
    let p:=onlineReplay k cap σ i;let ctl:=p.1;let size:=prefixSize k σ B.start;let liveSize:=prefixSize k σ A.start
    let η:=laneWords B.tag v
    let ar:=releasedEdit (some o)
    let m:=retiredCells L ω k σ B.start;let old:=m-sweptSlots m (phaseLength ctl.baseSize) ctl.age
    DemandMatches (demand R cap slice k σ last w) ω v → bankStart L ω [k] (σ.map Op.words) op=some st →
    bankRun L ω st before=c → reach c → ServiceBoundary R cap slice k σ last i ω v o c →
    m+1<2^(w-1) → SourceJobTimes R η k size B.history (K*size) V → SourceJobCells R η k size B.history T →
    SourceJobCells R (laneWords A.tag v) k liveSize A.history S →
    let work:=sweptSlots m (phaseLength ctl.baseSize) (ctl.age+1)-sweptSlots m (phaseLength ctl.baseSize) ctl.age
    let logs:=(ctl.logRev.reverse++ar).length;let sz:=max (TextScan.nextLength ctl.textLength o) (2^k)
    ∃ a b l,a≤(29+(⌊V⌋₊+1)*(R.length+25))*cap+29 ∧ b≤6*work+33 ∧ l≤400+R.length+5*(Nat.clog 2 logs+Nat.clog 2 sz) ∧
      let x:=bankRun L ω c a;let sw:=bankRun L ω c (a+b);let endState:=bankRun L ω c (a+b+l)
      x.cpu.pc=loc .sweep ∧ NativeClockHeader sw (ctl.advance k cap o) ∧
      (bankKeys sw ctl.roles.retired.val).card=m-sweptSlots m (phaseLength ctl.baseSize) (ctl.age+1) ∧
      sw.cells.support.card+work=x.cells.support.card ∧ endState.cpu.pc=loc .waitInput ∧
      bankComplete L ω c=some endState ∧ BankCompleted L endState ∧
      endState.cpu.output=c.cpu.output ∧ endState.cpu.input=[] ∧
      (∀j≤a+b+l,(bankRun L ω c j).cells.support.card≤610*(1+nAt k σ op)+⌊S⌋₊+⌊T⌋₊+old) ∧
      (ctl.switches=false → l=0 ∧ endState=sw) ∧
      (ctl.switches=true → LaunchImage.view endState=LaunchImage.result R true (LaunchImage.view sw) logs sz (ctl.advance k cap o).roles.background (ctl.advance k cap o).roles.retired) := by

  intro op L loc A B init reach p ctl size liveSize η ar m old matchNow start path reached service mFit times mems liveCells work logs newSize
  have ctlInfo:=(online_fifo_controller k cap σ (flush k hk σ valid) i (List.getElem?_eq_some_iff.mp got).choose.le).1
  have represented:=service
  obtain ⟨cb,empty,fixed,clock,_,newLen,logCount,_,_,_,_,_,quota,bankCount,_⟩:=service
  have scale:ctl.baseSize=size:=ctlInfo.baseSize
  have szBound:size≤ maxLen k σ:=size_bound k σ B.start (ctlInfo.started.trans (List.getElem?_eq_some_iff.mp got).choose.le)
  have sizeMin:2^k≤ size:=le_max_right ..
  have length:ctl.textLength≤ maxLen k σ:=by
    have rr:=size_bound k σ i (List.getElem?_eq_some_iff.mp got).choose.le
    change max (textAt σ i).length (2^k)≤_ at rr;rw [ctlInfo.textLength];omega
  have plus:TextScan.nextLength ctl.textLength o≤ctl.textLength+1:=by cases o <;>simp [TextScan.nextLength] <;>split <;>omega
  have nextLe:newSize≤ maxLen k σ+1:=by dsimp only [newSize];omega
  have ageB:ctl.age<phaseLength ctl.baseSize:=by rw [ctlInfo.age,ctlInfo.baseSize];exact ctlInfo.beforeEnd
  have count:=queueGrowth k cap σ i
  change ctl.queue.edits.length≤ctl.age ∧ ctl.logRev.length≤ctl.age at count
  have arr:ar.length≤1:=by cases o <;>simp [ar,releasedEdit]
  have countLe:logs≤ctl.age+1:=by change (ctl.logRev.reverse++ar).length≤ctl.age+1;rw [List.length_append,List.length_reverse];omega
  have co:2^Nat.clog 2 logs<2^(w-1):=by have :=ceiling logs;simp only [phaseLength] at ageB;omega
  have sz:2^Nat.clog 2 newSize<2^(w-1):=by have :=ceiling newSize;omega
  let bound:=600*(1+nAt k σ op)+⌊S⌋₊+⌊T⌋₊+old
  have perform (a:ℕ) (x:BankConfig w) (yes:bankRun L ω c a=x)
      (timeA:a≤(29+(⌊V⌋₊+1)*(R.length+25))*cap+29) (xpc:x.cpu.pc=loc .sweep) (xinp:x.cpu.input=[]) (xout:x.cpu.output=c.cpu.output)
      (same:∀r∈needed,x.cpu.mem r=c.cpu.mem r) (retCount:(bankKeys x ctl.roles.retired.val).card=old)
      (peak:∀j≤a,(bankRun L ω c j).cells.support.card≤bound) :
      ∃ b l,b≤6*work+33 ∧ l≤400+R.length+5*(Nat.clog 2 logs+Nat.clog 2 newSize) ∧
        let sw:=bankRun L ω c (a+b);let f:=bankRun L ω c (a+b+l)
        NativeClockHeader sw (ctl.advance k cap o) ∧ (bankKeys sw ctl.roles.retired.val).card=m-sweptSlots m (phaseLength ctl.baseSize) (ctl.age+1) ∧
        sw.cells.support.card+work=x.cells.support.card ∧ f.cpu.pc=loc .waitInput ∧ bankComplete L ω c=some f ∧ BankCompleted L f ∧
        f.cpu.output=c.cpu.output ∧ f.cpu.input=[] ∧
        (∀j≤a+b+l,(bankRun L ω c j).cells.support.card≤610*(1+nAt k σ op)+⌊S⌋₊+⌊T⌋₊+old) ∧
        (ctl.switches=false → l=0 ∧ f=sw) ∧ (ctl.switches=true → LaunchImage.view f=LaunchImage.result R true (LaunchImage.view sw) logs newSize (ctl.advance k cap o).roles.background (ctl.advance k cap o).roles.retired):=by
    have xc:NativeClockHeader x ctl:=by
      obtain ⟨p1,p2,p3,p4,p5,p6⟩:=clock
      exact ⟨(same _ (by decide)).trans p1,(same _ (by decide)).trans p2,(same _ (by decide)).trans p3,(same _ (by decide)).trans p4,(same _ (by decide)).trans p5,(same _ (by decide)).trans p6⟩
    have const (r val:ℕ) (h:r∈needed) (mem:(r,val)∈phaseFixed k cap slice w):x.cpu.mem r=BitVec.ofNat w val:=(same r h).trans (fixed r val mem)
    obtain ⟨b,l,timeB,timeL,ctrl,oldAfter,freed,endPC,_,completed,out,_,inp,sp,skip,rot⟩:=
      native_fifo_sweep_to_external_read linked rel retire clk R cap slice w ω x ctl k o m (phaseLength ctl.baseSize) ctl.age xpc xc
        ((same _ (by decide)).trans quota) (const _ 0 (by decide) (by simp [Reg.zero,phaseFixed])) (const _ 1 (by decide) (by simp [Reg.one,phaseFixed]))
        (const _ 0 (by decide) (by simp [Reg.retireBase,phaseFixed])) (const _ 1 (by decide) (by simp [Reg.retireBase,phaseFixed])) retCount
        (const _ (2^k) (by decide) (by simp [Reg.minimum,phaseFixed])) ((same _ (by decide)).trans newLen)
        (const _ 1 (by decide) (by simp [Reg.clockBase,phaseFixed])) (const _ 0 (by decide) (by simp [Reg.clockBase,phaseFixed])) (const _ cap (by decide) (by simp [Reg.clockBase,phaseFixed]))
        (const _ 7 (by decide) (by simp [Reg.clockBase,phaseFixed])) (const _ 8 (by decide) (by simp [Reg.clockBase,phaseFixed])) mFit
        (by simp only [phaseLength] at ageB;omega) (by omega) (by omega) xinp logs ((same _ (by decide)).trans logCount) co sz
    have sweepEq:bankRun L ω c (a+b)=bankRun L ω x b:=by rw [runAdd,yes]
    have endEq:bankRun L ω c (a+b+l)=bankRun L ω x (b+l):=by rw [Nat.add_assoc,runAdd L ω c a,yes]
    refine ⟨b,l,timeB,timeL,?_⟩;dsimp only;rw [sweepEq,endEq]
    refine ⟨ctrl,oldAfter,freed,endPC,endEq ▸ finalState L ω c (a+b+l) (endEq ▸ completed),completed,out.trans xout,inp,?_,skip,rot⟩
    intro j hj
    have xBound:=peak a le_rfl;rw [yes] at xBound
    by_cases earlier:j≤a
    · exact (peak j earlier).trans (by dsimp only [bound];omega)
    · have off:j=a+(j-a):=by omega
      have tail:=sp (j-a) (by omega)
      rw [off,runAdd,yes];exact tail.trans (by dsimp only [bound] at xBound;omega)
  rcases cb with ⟨pc,ready⟩|⟨pc,zeroCredit⟩
  · obtain ⟨head,a,_,ta,atX,emp,out,lanes,_,peak,price⟩:=native_fifo_charged_service_from_boundary core jobs linked scan R cap slice k flush hk σ valid last i o got width ω v st c before K V S T matchNow start path reached represented pc ready times mems liveCells
    let x:=bankRun L ω c a
    have high:128 ≤ sourceMarks R ctl.roles.background:=by simp [sourceMarks]
    have same (r:ℕ) (used:r∈needed):x.cpu.mem r=c.cpu.mem r:=by
      simp only [needed,List.mem_cons,List.not_mem_nil,or_false] at used
      exact lanes.regs r (by omega) (by omega) (by simp;omega) (Or.inl (lt_of_lt_of_le (by omega) high))
    have retCount:(bankKeys x ctl.roles.retired.val).card=old:=(sameCount (lanes.banks _ (by have z:=ctlInfo.distinct.2.1;exact (fun he=>z (Fin.ext he.symm))) (by simp;omega))).trans bankCount
    obtain ⟨b,l,tb,tl,rest⟩:=perform a x rfl ta atX emp out same retCount (fun j hj=>(peak j hj).2.trans price)
    exact ⟨a,b,l,ta,tb,tl,atX,rest⟩
  · have price:=native_fifo_service_boundary_footprint R cap slice k flush hk σ valid last i o got ω v st c before S T start path represented mems liveCells
    have cp:c.cells.support.card≤bound:=by change c.cells.support.card+10≤bound at price;omega
    obtain ⟨b,l,tb,tl,rest⟩:=perform 0 c rfl (Nat.zero_le _) pc empty rfl (fun _ _=>rfl) bankCount (fun j hj=>Nat.eq_zero_of_le_zero hj ▸ cp)
    exact ⟨0,b,l,Nat.zero_le _,tb,tl,pc,rest⟩
