-- Prove2me | solution 1 for PvsNP.NativeRankedWatchTape.zero_emission_with_one_tape_ranking
-- status  : ACCEPTED   (prove)
-- author  : @Jie Luo
-- created : 2026-12-06T05:29:14.854062+00:00
-- url     : https://prove2.me/submissions/dc117cfa-94f7-4c1b-b343-c96b92d8f50b

import Mathlib
import Definitions.hex_0f.hex_28.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Universal_Basic

set_option autoImplicit false

open Turing.MultiTapeTM.Universal

namespace PvsNP.DescStackMicrosteps
open Turing.MultiTapeTM.Universal
abbrev TapeAction := Option (Option ℕ) × SignType

private def blankTape : Tape := ⟨0, [], []⟩

def tapeAt (ts : List Tape) (i : ℕ) : Tape := ts[i]?.getD blankTape

def actAt (as : List TapeAction) (i : ℕ) : TapeAction := as[i]?.getD (none, .zero)

theorem applyTapes_length (ts : List Tape) (as : List TapeAction) :
    (applyTapes ts as).length = ts.length := by
  induction ts generalizing as with
  | nil => rfl
  | cons t ts ih =>
    cases as with
    | nil => rfl
    | cons a as => simp [applyTapes, ih]

theorem tapeAt_applyTapes (ts : List Tape) (as : List TapeAction) (i : ℕ)
    (hi : i < ts.length) :
    tapeAt (applyTapes ts as) i = (tapeAt ts i).apply (actAt as i) := by
  induction i generalizing ts as with
  | zero =>
    cases ts with
    | nil => simp at hi
    | cons t ts =>
      cases as with
      | nil => rfl
      | cons a as => rfl
  | succ i ih =>
    cases ts with
    | nil => simp at hi
    | cons t ts =>
      cases as with
      | nil => rfl
      | cons a as =>
        exact ih ts as (Nat.lt_of_succ_lt_succ hi)

theorem work_read_list {n : ℕ} (ts : List Tape) (h : ts.length = n) :
    List.ofFn (fun i : Fin n => (tapeAt ts i.val).read) = ts.map Tape.read := by
  subst n
  have hl : List.ofFn (fun i : Fin ts.length => tapeAt ts i.val) = ts := by
    have hfun : (fun i : Fin ts.length => tapeAt ts i.val) = fun i => ts[i.val]'i.isLt := by
      funext i
      simp [tapeAt]
    rw [hfun]
    exact List.ofFn_getElem
  exact (List.map_ofFn (g := Tape.read)).symm.trans (congrArg (List.map Tape.read) hl)

/-- A missing row halts without altering input position, work tapes or
output. An already halted state also stutters. -/
private def stopAct : Act := ⟨.zero, [], none, none⟩

def selectAct (d : Desc) (state : Option ℕ) (input : Option ℕ) (reads : List (Option ℕ)) : Act :=
  match state with
  | none => stopAct
  | some q =>
    match d.table.find? (·.1 = ⟨q, input, reads⟩) with
    | none => stopAct
    | some row => row.2

theorem step_eq_selectAct (d : Desc) (x : List ℕ) (c : SCfg) :
    let a := selectAct d c.state (inputSymbol x c.inputPos) (c.workTapes.map Tape.read)
    step d x c = (a.apply x c, a.output) := by
  obtain ⟨st, ip, ts⟩ := c
  cases st with
  | none =>
    cases ts <;> rfl
  | some q =>
    change (match d.table.find? (·.1 = ⟨q, inputSymbol x ip, ts.map Tape.read⟩) with
      | none => (SCfg.mk none ip ts, none)
      | some row => (row.2.apply x ⟨some q, ip, ts⟩, row.2.output)) = _
    unfold selectAct
    dsimp only
    cases h : d.table.find? (·.1 = ⟨q, inputSymbol x ip, ts.map Tape.read⟩) with
    | none => cases ts <;> rfl
    | some row => rfl

end PvsNP.DescStackMicrosteps

namespace PvsNP.WorkTapeAlphabet

open Turing.MultiTapeTM.Universal

abbrev Symbol := Option ℕ
abbrev Alphabet := Finset Symbol
abbrev Alphabets := List Alphabet
abbrev TapeOp := Option Symbol × SignType

/-- Test whether a read key lies in the product of the declared alphabets.
A key of the wrong arity cannot be a possible read. -/
def admitted : Alphabets → List Symbol → Bool
  | [], [] => true
  | A :: As, v :: vs => decide (v ∈ A) && admitted As vs
  | _, _ => false

/-- Missing actions leave the remaining tapes alone. Actions beyond the
last work tape also have no effect in the native semantics. -/
def writesWithin : Alphabets → List TapeOp → Bool
  | A :: As, (write,_) :: more =>
      write.elim true (fun symbol => decide (symbol ∈ A)) && writesWithin As more
  | _, _ => true

@[simp] theorem writesWithin_nil (As : Alphabets) : writesWithin As [] = true := by
  cases As <;> rfl

def TapeOK (A : Alphabet) (t : Tape) : Prop :=
  none ∈ A ∧ (∀ a ∈ t.left, a ∈ A) ∧ ∀ a ∈ t.right, a ∈ A

def TapesOK : Alphabets → List Tape → Prop
  | [], [] => True
  | A :: As, t :: ts => TapeOK A t ∧ TapesOK As ts
  | _, _ => False

private theorem list_head_ok {A : Alphabet} {xs : List Symbol}
    (blank : none ∈ A) (contents : ∀ a ∈ xs, a ∈ A) : xs.headD none ∈ A := by
  cases xs with
  | nil => exact blank
  | cons first rest => exact contents first (by simp)

private theorem tape_move_ok (A : Alphabet) (t : Tape) (compatible : TapeOK A t)
    (m : SignType) : TapeOK A (t.move m) := by
  obtain ⟨blank,left,right⟩ := compatible
  cases m with
  | zero => exact ⟨blank,left,right⟩
  | pos =>
    refine ⟨blank,?_,fun a ha => right a (List.mem_of_mem_tail ha)⟩
    intro a present
    rcases List.mem_cons.mp present with rfl | h
    · exact list_head_ok blank right
    · exact left a h
  | neg =>
    refine ⟨blank,fun a ha => left a (List.mem_of_mem_tail ha),?_⟩
    intro a present
    rcases List.mem_cons.mp present with rfl | h
    · exact list_head_ok blank left
    · exact right a h

private theorem tape_write_ok (A : Alphabet) (t : Tape) (compatible : TapeOK A t)
    (symbol : Symbol) (allow : symbol ∈ A) : TapeOK A (t.write symbol) := by
  refine ⟨compatible.1,compatible.2.1,?_⟩
  intro a present
  rcases List.mem_cons.mp present with rfl | inner
  · exact allow
  · exact compatible.2.2 a (List.mem_of_mem_tail inner)

private theorem tape_apply_ok (A : Alphabet) (t : Tape) (good : TapeOK A t)
    (op : TapeOp) (fit : op.1.elim true (fun symbol => decide (symbol ∈ A)) = true) :
    TapeOK A (t.apply op) := by
  rcases op with ⟨write,move⟩
  apply tape_move_ok
  cases write with
  | none => exact good
  | some v => exact tape_write_ok A t good v (of_decide_eq_true fit)

/-- Every sequence of permitted writes and moves preserves the support
invariant of both halves of every tape. -/
theorem applyTapes_ok (As : Alphabets) (ts : List Tape) (ops : List TapeOp)
    (good : TapesOK As ts) (fit : writesWithin As ops = true) :
    TapesOK As (applyTapes ts ops) := by
  induction As generalizing ts ops with
  | nil =>
    cases ts with
    | nil => trivial
    | cons t ts => exact False.elim good
  | cons A As ih =>
    cases ts with
    | nil => exact False.elim good
    | cons t ts =>
      cases ops with
      | nil => exact good
      | cons op rest =>
        rcases op with ⟨write,move⟩
        have both : write.elim true (fun a => decide (a ∈ A)) = true ∧
            writesWithin As rest = true := Bool.and_eq_true_iff.mp fit
        exact ⟨tape_apply_ok A t good.1 (write,move) both.1,ih _ _ good.2 both.2⟩

theorem reads_admitted (As : Alphabets) (ts : List Tape) (good : TapesOK As ts) :
    admitted As (ts.map Tape.read) = true := by
  induction As generalizing ts with
  | nil =>
    cases ts with
    | nil => rfl
    | cons t ts => exact False.elim good
  | cons A As ih =>
    cases ts with
    | nil => exact False.elim good
    | cons t ts =>
      exact Bool.and_eq_true_iff.mpr ⟨decide_eq_true (list_head_ok good.1.1 good.1.2.2),ih ts good.2⟩

theorem init_ok (d : Desc) (As : Alphabets) (width : As.length = d.tapes)
    (blank : ∀ A ∈ As, none ∈ A) : TapesOK As (init d).workTapes := by
  change TapesOK As (List.replicate d.tapes ⟨0,[],[]⟩)
  rw [← width]
  clear width d
  induction As with
  | nil => trivial
  | cons A As ih =>
    exact ⟨⟨blank A (by simp),by simp,by simp⟩, ih (fun B hb => blank B (by simp [hb]))⟩

end PvsNP.WorkTapeAlphabet

namespace PvsNP.RankedReachability

/-- A trace whose silent edges strictly decrease a positive natural ranking
must exhibit the designated event within the initial rank. The invariant
and rank can refer to a sound projection of the concrete state. -/
theorem reaches_by_initial_rank {S : Type*} (states : ℕ → S) (event : ℕ → Prop)
    (invariant : S → Prop) (rank : S → ℕ) (T : ℕ)
    (initial : invariant (states 0)) (budget : rank (states 0) ≤ T)
    (positive : ∀ s, invariant s → 0 < rank s)
    (progress : ∀ t < T, invariant (states t) →
      event t ∨ (invariant (states (t + 1)) ∧ rank (states (t + 1)) < rank (states t))) :
    ∃ t < T, event t := by
  by_contra never
  have all (t : ℕ) (within : t ≤ T) :
      invariant (states t) ∧ rank (states t) + t ≤ rank (states 0) := by
    induction t with
    | zero => exact ⟨initial, by simp⟩
    | succ t previous =>
      obtain ⟨visible, small⟩ := previous (by omega)
      rcases progress t (by omega) visible with seen | ⟨next, decreases⟩
      · exact (never ⟨t, by omega, seen⟩).elim
      · exact ⟨next, by omega⟩
  obtain ⟨last, small⟩ := all T le_rfl
  have nonzero := positive _ last
  omega

end PvsNP.RankedReachability

namespace PvsNP.NativeRankedWatchTape

open Turing.MultiTapeTM.Universal
open PvsNP.DescStackMicrosteps PvsNP.WorkTapeAlphabet PvsNP.RankedReachability

/-- Only the scanner state, input coordinate and one work tape are kept.
The other work tapes are observed through a read tuple. -/
structure WatchView where
  state : Option ℕ
  input : ℕ
  watch : Tape

def project (index : ℕ) (c : SCfg) : WatchView :=
  ⟨c.state, c.inputPos, tapeAt c.workTapes index⟩

def watchStep (d : Desc) (x : List ℕ) (index : ℕ) (v : WatchView)
    (reads : List (Option ℕ)) : WatchView × Option ℕ :=
  let input := inputSymbol x v.input
  let act := selectAct d v.state input reads
  (⟨act.state, moveInput v.input input act.inputTape, v.watch.apply (actAt act.workTapes index)⟩,
    act.output)

theorem watchStep_exact (d : Desc) (x : List ℕ) (index : ℕ) (c : SCfg)
    (hasWatch : index < c.workTapes.length) :
    watchStep d x index (project index c) (c.workTapes.map Tape.read) =
      (project index (step d x c).1, (step d x c).2) := by
  rw [step_eq_selectAct]
  simp only [project, watchStep, Act.apply, tapeAt_applyTapes _ _ _ hasWatch]

private theorem selected_writesWithin (d : Desc) (As : Alphabets)
    (valid : ∀ row ∈ d.table, writesWithin As row.2.workTapes = true)
    (state : Option ℕ) (input : Option ℕ) (reads : List (Option ℕ)) :
    writesWithin As (selectAct d state input reads).workTapes = true := by
  cases state with
  | none =>
    change writesWithin As [] = true
    simp
  | some q =>
    simp only [selectAct]
    cases selection : d.table.find? (·.1 = ⟨q, input, reads⟩) with
    | none =>
      change writesWithin As [] = true
      simp
    | some row => exact valid row (List.mem_of_find?_eq_some selection)

private def run (d : Desc) (x : List ℕ) (t : ℕ) : SCfg × List ℕ :=
  (stepOut d x)^[t] (init d, [])

private theorem run_succ (d : Desc) (x : List ℕ) (t : ℕ) :
    run d x (t+1) = stepOut d x (run d x t) := by
  unfold run
  exact Function.iterate_succ_apply' _ _ _

private theorem run_tapes (d : Desc) (x : List ℕ) (t : ℕ) :
    (run d x t).1.workTapes.length = d.tapes := by
  induction t with
  | zero => simp [run, init]
  | succ t previous =>
    rw [run_succ, stepOut, step_eq_selectAct]
    exact (applyTapes_length _ _).trans previous

private theorem run_tapesOK (d : Desc) (x : List ℕ) (As : Alphabets)
    (width : As.length = d.tapes) (blanks : ∀ A ∈ As, none ∈ A)
    (allowed : ∀ row ∈ d.table, writesWithin As row.2.workTapes = true) (t : ℕ) :
    TapesOK As (run d x t).1.workTapes := by
  induction t with
  | zero => exact init_ok d As width blanks
  | succ t old =>
    rw [run_succ, stepOut, step_eq_selectAct]
    exact applyTapes_ok _ _ _ old (selected_writesWithin d As allowed _ _ _)

private theorem mem_run_output_at (d : Desc) (x : List ℕ) (T v : ℕ) :
    v ∈ (run d x T).2 ↔ ∃ t < T, (step d x (run d x t).1).2 = some v := by
  induction T with
  | zero => simp [run]
  | succ T previous =>
    rw [run_succ, stepOut, List.mem_append, previous]
    have last : v ∈ (step d x (run d x T).1).2.toList ↔
        (step d x (run d x T).1).2 = some v := by
      cases output : (step d x (run d x T).1).2 <;> simp [eq_comm]
    rw [last]
    constructor
    · rintro (⟨t, inside, emits⟩ | lastTick)
      · exact ⟨t, by omega, emits⟩
      · exact ⟨T, by omega, lastTick⟩
    · rintro ⟨t, before, tick⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp before with earlier | same
      · exact Or.inl ⟨t, earlier, tick⟩
      · exact Or.inr (same ▸ tick)

/-- A positive bounded native verdict can be certified using only one
work tape, even if the hidden tapes grow without bound. The rule
universally quantifies over the finite permitted hidden scan tuples. -/
theorem zero_of_ranked_watch_tape (d : Desc) (x : List ℕ) (T : ℕ)
    (index : Fin d.tapes) (As : Alphabets) (width : As.length = d.tapes)
    (blanks : ∀ A ∈ As, none ∈ A)
    (allowed : ∀ row ∈ d.table, writesWithin As row.2.workTapes = true)
    (invariant : WatchView → Prop) (rank : WatchView → ℕ)
    (initial : invariant (project index (init d))) (budget : rank (project index (init d)) ≤ T)
    (positive : ∀ v, invariant v → 0 < rank v)
    (progress : ∀ v reads, invariant v → admitted As reads = true →
      reads[index.val]? = some v.watch.read →
      let next := watchStep d x index v reads
      next.2 = some 0 ∨ (invariant next.1 ∧ rank next.1 < rank v)) :
    0 ∈ (simulate d x T).1 := by
  let views := fun t => project index (run d x t).1
  let event := fun t => (step d x (run d x t).1).2 = some 0
  have found := reaches_by_initial_rank views event invariant rank T initial budget positive ?_
  · exact (mem_run_output_at d x T 0).mpr found
  · intro t _ inInv
    let c := (run d x t).1
    have length : c.workTapes.length = d.tapes := run_tapes d x t
    have inRange : index.val < c.workTapes.length := length.symm ▸ index.isLt
    have good : TapesOK As c.workTapes := run_tapesOK d x As width blanks allowed t
    have admittedReads : admitted As (c.workTapes.map Tape.read) = true :=
      reads_admitted As _ good
    have watched : (c.workTapes.map Tape.read)[index.val]? =
        some (project index c).watch.read := by
      have found : c.workTapes[index.val]? = some (c.workTapes[index.val]'inRange) :=
        List.getElem?_eq_getElem inRange
      simp [project, tapeAt, found]
    have advances :=
      progress (project index c) (c.workTapes.map Tape.read) inInv admittedReads watched
    dsimp only at advances
    rw [watchStep_exact d x index c inRange] at advances
    have nextView : views (t+1) = project index (step d x c).1 := by
      simp [views, run_succ, stepOut, c]
    change event t ∨ (invariant (views (t+1)) ∧ rank (views (t+1)) < rank (views t))
    rw [nextView]
    exact advances

end PvsNP.NativeRankedWatchTape


open PvsNP.NativeRankedWatchTape PvsNP.WorkTapeAlphabet PvsNP.DescStackMicrosteps

private theorem explicit_reads_iff (As : Alphabets) (reads : List (Option ℕ)) :
    List.Forall₂ (fun A symbol => symbol ∈ A) As reads ↔ admitted As reads = true := by
  induction As generalizing reads with
  | nil => cases reads <;> simp [admitted]
  | cons A rest ih =>
    cases reads with
    | nil => simp [admitted]
    | cons symbol tail => simp [admitted, ← ih, List.forall₂_cons]

private theorem explicit_writes_iff (As : Alphabets) (ops : List TapeOp) :
    (∀ pair ∈ As.zip ops, ∀ s, pair.2.1 = some s → s ∈ pair.1) ↔
      writesWithin As ops = true := by
  induction As generalizing ops with
  | nil => cases ops <;> simp [writesWithin]
  | cons A rest ih =>
    cases ops with
    | nil => simp
    | cons op tail =>
      obtain ⟨write, move⟩ := op
      cases write <;> simp [List.zip, writesWithin, ← ih]


theorem solution (d : Desc) (x : List ℕ) (T : ℕ)
    (index : Fin d.tapes) (alphabets : List (Finset (Option ℕ)))
    (width : alphabets.length = d.tapes)
    (blankAllowed : ∀ A ∈ alphabets, none ∈ A)
    (rowsWithin : ∀ row ∈ d.table, ∀ pair ∈ alphabets.zip row.2.workTapes,
      ∀ symbol, pair.2.1 = some symbol → symbol ∈ pair.1)
    (invariant : (Option ℕ × ℕ × Tape) → Prop)
    (rank : (Option ℕ × ℕ × Tape) → ℕ)
    (initial : invariant (some d.q₀, 1, ⟨0, [], []⟩))
    (budget : rank (some d.q₀, 1, ⟨0, [], []⟩) ≤ T)
    (positive : ∀ v, invariant v → 0 < rank v)
    (progress : ∀ v reads, invariant v →
      List.Forall₂ (fun A symbol => symbol ∈ A) alphabets reads →
      reads[index.val]? = some v.2.2.read →
      let given := inputSymbol x v.2.1
      let stop : Act := ⟨.zero, [], none, none⟩
      let act := match v.1 with
        | none => stop
        | some q =>
          match d.table.find? (fun entry : Key × Act => entry.1 = Key.mk q given reads) with
          | none => stop
          | some entry => entry.2
      let next : Option ℕ × ℕ × Tape :=
        (act.state, moveInput v.2.1 given act.inputTape,
          v.2.2.apply (act.workTapes[index.val]?.getD (none, .zero)))
      act.output = some 0 ∨ (invariant next ∧ rank next < rank v)) :
    0 ∈ (simulate d x T).1 := by
  let asTuple := fun v : WatchView => (v.state, v.input, v.watch)
  have first : asTuple (project index (init d)) = (some d.q₀, 1, ⟨0, [], []⟩) := by
    simp [asTuple, project, init, tapeAt, index.isLt]
  refine zero_of_ranked_watch_tape d x T index alphabets width blankAllowed ?_
    (invariant ∘ asTuple) (rank ∘ asTuple) ?_ ?_ ?_ ?_
  · intro row member
    exact (explicit_writes_iff _ _).mp (rowsWithin row member)
  · simpa [Function.comp_apply, first] using initial
  · simpa [Function.comp_apply, first] using budget
  · exact fun v good => positive (asTuple v) good
  · intro v reads good admitted consistent
    exact progress (asTuple v) reads good ((explicit_reads_iff _ _).mpr admitted) consistent


#print axioms solution
