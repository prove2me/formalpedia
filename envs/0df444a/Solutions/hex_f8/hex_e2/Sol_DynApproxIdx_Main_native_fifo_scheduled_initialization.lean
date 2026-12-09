-- Prove2me | solution 1 for DynApproxIdx.Main.native_fifo_scheduled_initialization
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-09T19:41:08.622132+00:00
-- url     : https://prove2.me/submissions/e7cdff91-4f55-4dcc-8ee7-243c85d892aa

import Theorems.hex_c5.hex_6b.Thm_DynApproxIdx_Main_native_fifo_half_phase_progress
import Theorems.hex_a0.hex_f0.Thm_DynApproxIdx_Main_native_fifo_initialization_slice
import Theorems.hex_f8.hex_d5.Thm_DynApproxIdx_Main_native_fifo_initialization_tape_prefix
import Theorems.hex_31.hex_96.Thm_DynApproxIdx_Main_native_fifo_matched_job_coins
open DynBrooks DynApproxIdx.Main DynApproxIdx.Main.NativeFIFO
set_option maxHeartbeats 1400000
private theorem shift {w} (R : Program) (η : ℕ→BitVec w) (x : Config w) (a b : ℕ) :
    run R η (run R η x a) b=run R η x (a+b) := by
  unfold run;rw [Nat.add_comm a b,Function.iterate_add_apply]
theorem solution (core : StreamingJobStepSpec) (linked : LinkedProgramSpec) (scan : OracleScanSpec)
    (R : Program) (K : ℝ) (cap k : ℕ) (flush : Flushes cap) (ctl : ReplayController) (scale : 2≤ctl.baseSize)
    (σ : List Op) (last op w : ℕ) (ω v : ℕ→BitVec w) :
    let q:=initialSteps K;let L:=program R cap q;let loc:=address R cap q
    let ask:=oracle R cap q k σ last w;let init:=initialCursor w k;let seen:=fun r=>(virtualLanes ask init v r).seen
    let tick:=hostTick L (σ.map Op.words) last ω;let id:=(backgroundScript k σ op).tag;let η:=laneWords id v
    let a:=ctl.age;let first:=(phaseLength ctl.baseSize+1)/2;let svc:=ctl.quota cap;let x:=initConfig w [k,ctl.baseSize]
    DemandMatches (pairedLaneDemand ask init) ω v → ∀ (τ : List Op) (V : ℝ),SourceJobTimes R η k ctl.baseSize τ (K*ctl.baseSize) V →
    ∃ N,N≤first*q ∧ ∀ (u : BankConfig w) (bg : Fin 3),
      let n:=PhaseSlicing.remaining first q N a;let s:=run R η x (N-n)
      let n':=PhaseSlicing.remaining first q N (a+1);let y:=run R η x (N-n')
      let done:=PhaseSlicing.ready first q N (a+1)
      (∃ h,tick^[h] init=⟨op,u⟩) → u.cpu.pc=loc .initSlice → u.cpu.mem Reg.one=1 → u.cpu.mem Reg.zero=0 → u.cpu.input=[] →
      PhaseSlicing.ready first q N a=false → u.cpu.mem Reg.initReady=0 →
      u.cpu.mem Reg.initQuota=BitVec.ofNat w q → u.cpu.mem Reg.service=BitVec.ofNat w svc → u.cpu.mem Reg.background=BitVec.ofNat w bg.val →
      max 6 (max q svc)<2^(w-1) → InitDispatch.Saved u s.input → SourcePCMarks u (sourceMarks R bg) R.length s.pc →
      (∀j,u.cells (bg.val,j)=s.mem j) → seen u.cpu.coinPos id=s.coinPos →
      ∃ t,n-n'≤t ∧ t≤(q+1)*(R.length+48) ∧ let d:=bankRun L ω u t
        d.cpu.pc=loc (if done then .serve else .sweep) ∧ d.cpu.mem Reg.initReady=(if done then 1 else 0) ∧
        (done=false → InitDispatch.Saved d y.input) ∧ SourcePCMarks d (sourceMarks R bg) R.length y.pc ∧
        (∀j,d.cells (bg.val,j)=y.mem j) ∧ (∀ b≠bg.val,∀j,d.cells (b,j)=u.cells (b,j)) ∧
        (∀ r,2≤r → (r<16 ∨ 22≤r) → r∉([24,103,104,105,106,107,108]:List ℕ) →
          (r<sourceMarks R bg ∨ sourceMarks R bg+R.length≤r) → d.cpu.mem r=u.cpu.mem r) ∧
        d.cpu.input=[] ∧ d.cpu.output=u.cpu.output ∧ d.cpu.coinPos=u.cpu.coinPos+(y.coinPos-s.coinPos) ∧
        seen d.cpu.coinPos id=y.coinPos ∧ (∀ j≠id,seen d.cpu.coinPos j=seen u.cpu.coinPos j) ∧
        ∀j≤t,¬BankCompleted L (bankRun L ω u j) ∧ ∃ i≤n-n',((bankRun L ω u j).cells.support.card:ℕ∞)≤
          (otherBankCells u bg.val:ℕ∞)+usedCells (run R η s i)+1 := by
  intro q L loc ask init seen tick id η a first svc x matched τ V times
  obtain ⟨_,schedule,source⟩:=native_fifo_half_phase_progress cap flush ctl scale
  obtain ⟨N,deadline,_,suffix⟩:=source R K k w η τ V times
  refine ⟨N,deadline,?_⟩
  intro u bg n s n' y done reached pc one zero empty flag reg quota credit bank fit saved marks data counter
  let spent:=if svc=0 then min n q else n
  obtain ⟨total,next,_,budget,bounded⟩:=schedule q N
  dsimp only [first,a] at flag
  simp only [flag,Bool.false_eq_true,if_false,Bool.false_or] at total next budget bounded
  change spent+n'=n at total
  change decide (n<q ∨ svc≠0)=done at next
  obtain ⟨budget,close⟩:=budget trivial
  change spent≤q ∨ 0<svc at budget
  have limit : spent≤q:=bounded deadline
  have eqsp : n-n'=spent := by omega
  have upto : spent≤n:=by omega
  obtain ⟨closed,running,_⟩:=suffix a
  change IsCompleted R (run R η s n) at closed
  change ∀i<n,jobRunning R (run R η s i) at running
  have exec : ∀ i<spent,jobRunning R (run R η s i):=fun i h=>running i (by omega)
  have st : if done then ¬(q ≤ spent ∧ svc=0) ∧ IsCompleted R (run R η s spent) else spent=q ∧ svc=0 := by
    rw [next] at close
    change (if done then ¬(q ≤ spent ∧ svc=0) ∧ spent=n else spent=q ∧ svc=0) at close
    by_cases yes:done=true
    · rw [if_pos yes] at close ⊢; exact ⟨close.1,close.2 ▸ closed⟩
    · rw [if_neg yes] at close ⊢;exact close
  have get := native_fifo_initialization_tape_prefix core linked R cap q k σ last op w ω v u s q svc bg reached pc one zero empty reg quota credit bank fit saved marks data counter
  have route (c : BankConfig w) (z : Config w) (h : List ℕ) (rc : ∃ t,tick^[t] init=⟨op,c⟩) (p:c.cpu.pc=loc (.initImage bg)) (o:c.cpu.mem Reg.one=1)
      (zz:c.cpu.mem Reg.zero=0) (em:c.cpu.input=[]) (mm:SourcePCMarks c (sourceMarks R bg) R.length z.pc) (hdr:JobInput c z h)
      (bankC:∀j,c.cells (bg.val,j)=z.mem j) (count:seen c.cpu.coinPos id=z.coinPos) :=
    (native_fifo_matched_job_coins linked scan core R cap q k σ last op 1 bg w ω v matched c z h rc
      (by omega) (by simp only [em,List.length_nil,Nat.zero_add];omega) p o zz mm hdr bankC count).1
  obtain ⟨coins,head,tail⟩:=get route spent budget exec
  obtain ⟨t,lo,hi,p,sv,fl,ms,ds,other,file,inp,out,pos,space⟩:=
    native_fifo_initialization_slice core linked R cap q w ω η u s q svc bg pc one zero empty reg quota credit bank fit saved marks data spent done budget exec st coins
  have nn:n≤N:=by dsimp [n,PhaseSlicing.remaining];split <;> omega
  have same : run R η s spent=y := by change run R η (run R η x (N-n)) spent=run R η x (N-n');rw [shift,show N-n+spent=N-n' by omega]
  rw [same] at sv ms ds pos head tail
  rw [eqsp]
  exact ⟨t,lo,hi.trans (Nat.mul_le_mul_right _ (by omega)),p,fl,sv,ms,ds,other,file,inp,out,pos,pos ▸ head,pos ▸ tail,space⟩
