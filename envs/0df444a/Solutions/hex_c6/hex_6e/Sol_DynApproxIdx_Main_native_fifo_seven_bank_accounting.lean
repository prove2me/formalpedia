-- Prove2me | solution 1 for DynApproxIdx.Main.native_fifo_seven_bank_accounting
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-09T19:46:51.918603+00:00
-- url     : https://prove2.me/submissions/21ecb490-8d92-46ec-af17-27d99515d6d8

import Definitions.hex_c3.hex_23.Def_DynApproxIdx_Main_NativeFIFOController

open DynBrooks DynApproxIdx.Main DynApproxIdx.Main.NativeFIFO
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

private def allowed : BankInstr → Prop
  | .put b .. => b<7
  | _ => True
private def Safe (xs : BankProgram) : Prop := ∀ i∈xs,allowed i
@[simp] private theorem safeNil : Safe [] := by intro i hi; simp at hi
@[simp] private theorem safeCons (x : BankInstr) (xs : BankProgram) : Safe (x::xs) ↔ allowed x ∧ Safe xs :=
  List.forall_mem_cons
@[simp] private theorem safeAppend (x y : BankProgram) : Safe (x++y) ↔ Safe x ∧ Safe y := List.forall_mem_append
private theorem safeFlat {α : Type} (xs : List α) (f : α→BankProgram) (h : ∀ i∈xs, Safe (f i)) : Safe (xs.flatMap f) := by
  intro x hx; obtain ⟨i,hi,hx⟩:=List.mem_flatMap.mp hx; exact h i hi x hx
private theorem offsetOk {i : BankInstr} (base : ℕ) (h : allowed i) : allowed (i.offsetRegs base) := by
  cases i with
  | core op => cases op <;> trivial
  | _ => exact h
@[simp] private theorem safeShift {xs : BankProgram} (base : ℕ) (h : Safe xs) : Safe (xs.map (BankInstr.offsetRegs base)) := by
  intro x hx; obtain ⟨i,hi,rfl⟩:=List.mem_map.mp hx; exact offsetOk _ (h i hi)
@[simp] private theorem loadSafe (dst value : ℕ) : Safe (loadNat dst value) := by
  rw [loadNat,safeCons]
  refine ⟨trivial,safeFlat _ _ ?_⟩
  intro bit _; split <;> simp [allowed,inc]
@[simp] private theorem markSafe (a n : ℕ) : Safe (mark a n) := by
  intro x hx; obtain ⟨i,_,rfl⟩:=List.mem_map.mp hx
  split <;> trivial
@[simp] private theorem choiceSafe (r : ℕ) (loc : Label→ℕ) (image : Fin 3→Label) : Safe (choose r loc image) := by
  simp [choose,neg,dec,jump,allowed]
private theorem dataSafe (op : BankDataOp) (b : ℕ) (hb : b<7) : Safe (op.block b) := by
  cases op <;> simp [BankDataOp.block,allowed,hb]
private theorem pieceSafe (op : VirtualStep) (b p : ℕ) (next : ℕ→ℕ) (blocked stuck : ℕ) (ready expose : Bool) (hb:b<7) :
    Safe (op.block b p next blocked stuck ready expose) := by
  cases op <;> cases ready <;> cases expose <;> simp [VirtualStep.block,allowed,hb,dataSafe]
private theorem safeAt (xs : BankProgram) (i : ℕ) (h : Safe xs) : allowed (xs[i]?.getD (.core .halt)) := by
  cases eq:xs[i]? with
  | none=>trivial
  | some x=>exact h _ (List.mem_of_getElem? eq)

private theorem slotSafe (α : CoroutineLayout) (R : Program) (i j : ℕ) (hb:α.bank<7) : allowed (α.slot R i j) := by
  unfold CoroutineLayout.slot
  split <;> first | trivial | skip
  split
  · exact safeAt _ _ (pieceSafe _ _ _ _ _ _ _ _ hb)
  · repeat' first | split | trivial
private theorem coroutineSafe (α : CoroutineLayout) (R : Program) (hb : α.bank<7) : Safe (α.code R) := by
  intro i hi; obtain ⟨index,rfl⟩:=List.mem_ofFn.mp hi
  split <;> first | trivial | skip
  split <;> first | trivial | exact slotSafe _ _ _ _ hb
private theorem imageSafe (θ : JobLayout) (R : Program) (hb : θ.bank<7) : Safe (θ.code R) := by
  simp [JobLayout.code,JobLayout.pre,replayPayload,allowed,coroutineSafe _ _ (show (θ.image R.length false).bank<7 from hb),coroutineSafe _ _ (show (θ.image R.length true).bank<7 from hb)]
private theorem blockSafe (R : Program) (cap initSteps : ℕ)
    (loc : Label→ℕ) (l : Label) : Safe (block R cap initSteps loc l) := by
  cases l with
  | liveImage b => exact imageSafe _ R (by change b.val<7;omega)
  | initImage b => exact imageSafe _ R (by change b.val<7;omega)
  | jobImage b => exact imageSafe _ R (by change b.val<7;omega)
  | workerImage => exact coroutineSafe _ _ (by change 3<7;decide)
  | _ =>
    simp [block,replayIngress,phaseClockCode,retirementBankCode,leafPrefix,writeNext,popQueue,pushQueue,
      queuePop,queuePush,bgToJob,jobToBg,swapRegs,virtualWord,neg,jump,inc,dec,clear,NativeFIFO.copy,
      allowed,queueBank,snapshotBank,BankInstr.offsetRegs,Instr.offsetRegs]

private def fits {w} (c : BankConfig w) : Prop := ∀ b,7≤b → ∀a,c.cells (b,a)=0
private theorem preserveStep {w} (L : BankProgram) (safe:Safe L) (ω : ℕ→BitVec w) (c : BankConfig w) (ok:fits c) :
    fits (bankStep L ω c) := by
  intro b large a
  unfold bankStep
  cases h:L[c.cpu.pc]? with
  | none=>exact ok _ large _
  | some ins=>
    have instr:=safe ins (List.mem_of_getElem? h)
    cases ins with
    | core | fetch | count=>exact ok _ large _
    | put k key x=>
      change k<7 at instr
      simp [Finsupp.update_apply,show b≠k by omega,show k≠b by omega,ok _ large]
    | pop k=>
      dsimp only
      split
      · simp [Finsupp.erase_apply,ok _ large]
      · exact ok _ large _
private theorem preserveRun {w} (L : BankProgram) (safe:Safe L) (ω : ℕ→BitVec w) (c : BankConfig w) (ok:fits c) (n) :
    fits (bankRun L ω c n) := by
  induction n with
  | zero=>exact ok
  | succ n ih=> rw [bankRun,Function.iterate_succ_apply'];exact preserveStep L safe ω _ ih
private theorem completeFit {w} (L : BankProgram) (s:Safe L) (ω : ℕ→BitVec w) (c d : BankConfig w) (ok:fits c)
    (someD:bankComplete L ω c=some d) : fits d := by
  unfold bankComplete at someD;split at someD
  · rcases Option.some.inj someD with rfl;exact preserveRun _ s _ _ ok _
  · cases someD
private theorem feedState {w} (L : BankProgram) (s:Safe L) (ω : ℕ→BitVec w) (ops : List (List ℕ))
    (start : Option (BankConfig w)) (ok:∀c,start=some c → fits c) (d) (hd:bankStateFrom L ω start ops=some d) : fits d := by
  induction ops generalizing start with
  | nil=> cases start with
    | none=>cases hd
    | some init=>exact ok _ hd
  | cons x rest ih=>cases start with
    | none=>cases hd
    | some init=>exact ih _ (fun c h=>completeFit L s ω _ c (show fits (bankFeed init x) from ok init rfl) h) hd
private theorem startFit {w} (L : BankProgram) (s:Safe L) (ω : ℕ→BitVec w) (inp : List ℕ) (ops : List (List ℕ)) (j : ℕ)
    (c : BankConfig w) (start:bankStart L ω inp ops j=some c) : fits c := by
  have init:fits (bankInit w inp):=fun _ _ _=>rfl
  cases j with
  | zero=>cases start;exact init
  | succ j=>
    cases h:bankStateFrom L ω (bankComplete L ω (bankInit w inp)) (ops.take j) with
    | none=>simp [bankStart,h] at start
    | some d=>cases g:ops[j]? with
      | none=>simp [bankStart,h,g] at start
      | some x=>
        have hc:bankFeed d x=c:=by simpa [bankStart,h,g] using start
        rw [←hc]; exact feedState L s ω _ _ (fun c h=>completeFit L s ω _ c init h) d h

private theorem bankCount {w} (c : BankConfig w) (b : ℕ) :
    (bankKeys c b).card=(c.cells.support.filter fun key=>key.1=b).card := by
  apply Finset.card_image_of_injOn
  intro x hx y hy same
  apply Prod.ext _ same
  exact (Finset.mem_filter.mp hx).2.trans (Finset.mem_filter.mp hy).2.symm
private theorem partition {w} (c : BankConfig w) (ok:fits c) :
    c.cells.support.card=∑ b∈Finset.range 7,(bankKeys c b).card := by
  simp only [bankCount,Finset.sum_card_fiberwise_eq_card_filter]
  congr 1;ext key;by_cases inside:key∈c.cells.support
  · have h:key.1<7 := by by_contra! h; exact Finsupp.mem_support_iff.mp inside (ok _ h _)
    simp [inside,h]
  · simp [inside]

private theorem stored {w} (d : BankConfig w) (b i : ℕ) : i∈bankKeys d b ↔ d.cells (b,i) ≠ 0 := by
  constructor
  · intro hm;obtain ⟨⟨j,a⟩,hmem,hkey⟩:=Finset.mem_image.mp hm
    obtain ⟨hcell,hb⟩:=Finset.mem_filter.mp hmem
    change j=b at hb;change a=i at hkey;subst j; subst a
    exact Finsupp.mem_support_iff.mp hcell
  · intro hm;exact Finset.mem_image.mpr ⟨(b,i),Finset.mem_filter.mpr ⟨Finsupp.mem_support_iff.mpr hm,rfl⟩,rfl⟩
private theorem fifoBound {w} (d : BankConfig w) (head : ℕ) (pending : List (QueueSlot w))
    (rows : ∀a,queueRead d.cells 4 a=if head≤a then (pending[a-head]?).getD default else default)
    (b : ℕ) (lo:4≤b) (hi:b≤6) : (bankKeys d b).card≤pending.length := by
  have subset:bankKeys d b⊆Finset.Ico head (head+pending.length) := by
    intro a ha; rw [Finset.mem_Ico]
    have nz: d.cells (b,a)≠0 := (stored _ _ _).mp ha
    by_contra! outside
    have zero:queueRead d.cells 4 a=default := by
      rw [rows];split
      · rw [List.getElem?_eq_none (by omega)];rfl
      · rfl
    interval_cases b
    · exact nz (congrArg QueueSlot.tag zero)
    · exact nz (congrArg QueueSlot.pos zero)
    · exact nz (congrArg QueueSlot.letter zero)
  simpa using Finset.card_le_card subset

theorem solution (R : Program) (cap slice w : ℕ) (ω : ℕ→BitVec w) (inp : List ℕ) (ops : List (List ℕ)) (i : ℕ)
    (c : BankConfig w) (start:bankStart (program R cap slice) ω inp ops i=some c) (t : ℕ) :
    let d:=bankRun (program R cap slice) ω c t
    (∀b,7≤b → ∀a,d.cells (b,a)=0) ∧ d.cells.support.card=∑ b∈Finset.range 7,(bankKeys d b).card ∧
    ∀ (roles : ReplayRoles),roles.live≠roles.background → roles.live≠roles.retired → roles.background≠roles.retired →
    ∀ (head : ℕ) (pending : List (QueueSlot w)),(∀a,queueRead d.cells 4 a=if head≤a then (pending[a-head]?).getD default else default) →
    d.cells.support.card≤(bankKeys d roles.live.val).card+(bankKeys d roles.background.val).card+(bankKeys d roles.retired.val).card+
      (bankKeys d snapshotBank).card+3*pending.length := by
  intro d
  have safe : Safe (program R cap slice) := safeFlat labels _ (fun l _=>blockSafe R cap slice _ l)
  have ok:fits d := preserveRun _ safe ω c (startFit _ safe ω inp ops i c start) t
  refine ⟨ok,partition _ ok,?_⟩
  intro roles xy xz yz head pending rows
  have four:=fifoBound d head pending rows 4 (by decide) (by decide)
  have five:=fifoBound d head pending rows 5 (by decide) (by decide)
  have six:=fifoBound d head pending rows 6 (by decide) (by decide)
  rw [partition _ ok]
  simp only [Finset.sum_range_succ,Finset.sum_range_zero,Nat.zero_add]
  obtain ⟨x,y,z⟩:=roles
  fin_cases x <;> fin_cases y <;> fin_cases z <;> simp_all [snapshotBank] <;> omega
