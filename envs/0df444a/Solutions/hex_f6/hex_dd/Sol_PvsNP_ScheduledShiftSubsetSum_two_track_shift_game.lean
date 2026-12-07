-- Prove2me | solution 1 for PvsNP.ScheduledShiftSubsetSum.two_track_shift_game
-- status  : ACCEPTED   (prove)
-- author  : @Jie Luo
-- created : 2026-12-06T10:18:47.686314+00:00
-- url     : https://prove2.me/submissions/3eb89a00-d190-4af0-aa49-647eebc4317a

import Mathlib

set_option autoImplicit false

namespace PvsNP.ScheduledShiftSubsetSum

abbrev Tracks (A : Type) := (ℤ → A) × (ℤ → A)

def copy {A : Type} (state : Tracks A) : Tracks A := (state.1, state.1)

def rightTick {A : Type} (state : Tracks A) : Tracks A :=
  (state.1, fun x => state.2 (x-1))

def merge {A : Type} [AddZeroClass A] (state : Tracks A) : Tracks A :=
  (fun x => state.1 x + state.2 x, fun _ => 0)

def block {A : Type} [AddZeroClass A] (duration : ℕ) (state : Tracks A) : Tracks A :=
  merge (rightTick^[duration] (copy state))

def run {A : Type} [AddZeroClass A] (initial : Tracks A) : List ℕ → Tracks A
  | [] => initial
  | weight :: rest => block weight (run initial rest)

def choices : List ℕ → ℤ → ℕ
  | [], x => if x = 0 then 1 else 0
  | weight :: rest, x => choices rest x + choices rest (x-weight)

private theorem shift_exact {A : Type} (t : ℕ) (state : Tracks A) :
    rightTick^[t] state = (state.1, fun x => state.2 (x-t)) := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [Function.iterate_succ_apply', ih]
    apply Prod.ext
    · rfl
    · funext x
      change state.2 (x-1-(t : ℤ)) = state.2 (x-(t+1 : ℕ))
      have same : x-1-(t : ℤ) = x-(t+1 : ℕ) := by push_cast; omega
      rw [same]

/-- Each optional shift is implemented by two fixed layers and a binary
number of repetitions of a unit shift layer. -/
theorem block_exact {A : Type} [AddZeroClass A] (t : ℕ) (state : Tracks A) (x : ℤ) :
    (block t state).1 x = state.1 x + state.1 (x-t) := by
  rw [block, shift_exact]
  rfl

def impulse {A : Type} [Zero A] (a : A) : Tracks A :=
  (fun x => if x=0 then a else 0, fun _ => 0)

/-- The endpoint has one copy of the initial value for each indexed
subset whose selected shifts sum to the target. -/
theorem run_exact {A : Type} [AddMonoid A] (a : A) (weights : List ℕ) (target : ℤ) :
    (run (impulse a) weights).1 target = choices weights target • a := by
  induction weights generalizing target with
  | nil =>
    by_cases same : target = 0 <;> simp [run, impulse, choices, same]
  | cons weight rest ih =>
    rw [run, block_exact, ih, ih, choices, add_nsmul]

def subsetHits : List ℕ → ℤ → Prop
  | [], x => x = 0
  | weight :: rest, x => subsetHits rest x ∨ subsetHits rest (x-weight)

theorem positive_choices_iff (weights : List ℕ) (target : ℤ) :
    0 < choices weights target ↔ subsetHits weights target := by
  induction weights generalizing target with
  | nil =>
    by_cases same : target = 0 <;> simp [choices, subsetHits, same]
  | cons weight rest ih =>
    simp only [choices, subsetHits, ← ih]
    omega

inductive Quantifier where
  | any
  | every

structure Move where
  quantifier : Quantifier
  zeroShift : ℕ
  oneShift : ℕ

def leftTick {A : Type} (state : Tracks A) : Tracks A :=
  (fun x => state.1 (x-1), state.2)

private theorem left_shift_exact {A : Type} (t : ℕ) (state : Tracks A) :
    leftTick^[t] state = (fun x => state.1 (x-t), state.2) := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [Function.iterate_succ_apply', ih]
    apply Prod.ext
    · funext x
      change state.1 (x-1-(t : ℤ)) = state.1 (x-(t+1 : ℕ))
      have same : x-1-(t : ℤ) = x-(t+1 : ℕ) := by push_cast; omega
      rw [same]
    · rfl

def quantifierGate (quantifier : Quantifier) : Bool → Bool → Bool :=
  match quantifier with
  | .any => (· || ·)
  | .every => (· && ·)

/-- The input to a block is copied, the two channels shift independently,
and a fixed Boolean gate combines the resulting symbols. -/
def quantifiedBlock (move : Move) (state : Tracks Bool) : Tracks Bool :=
  let shifted := rightTick^[move.oneShift] (leftTick^[move.zeroShift] (copy state))
  (fun x => quantifierGate move.quantifier (shifted.1 x) (shifted.2 x), fun _ => false)

theorem quantified_block_exact (move : Move) (state : Tracks Bool) (x : ℤ) :
    (quantifiedBlock move state).1 x =
      quantifierGate move.quantifier (state.1 (x-move.zeroShift)) (state.1 (x-move.oneShift)) := by
  unfold quantifiedBlock
  rw [left_shift_exact, shift_exact]
  rfl

def quantifiedRun (initial : Tracks Bool) : List Move → Tracks Bool
  | [] => initial
  | move :: rest => quantifiedBlock move (quantifiedRun initial rest)

/-- The physical order is the reverse of the quantifier order because a
query at the last update branches into the earlier layers. -/
def game (seed : ℤ → Bool) : List Move → ℤ → Prop
  | [], x => seed x = true
  | move :: rest, x =>
    match move.quantifier with
    | .any => ∃ bit : Bool, game seed rest (x - if bit then move.oneShift else move.zeroShift)
    | .every => ∀ bit : Bool, game seed rest (x - if bit then move.oneShift else move.zeroShift)

theorem quantified_run_iff (seed : ℤ → Bool) (moves : List Move) (target : ℤ) :
    (quantifiedRun (seed, fun _ => false) moves).1 target = true ↔ game seed moves target := by
  induction moves generalizing target with
  | nil => rfl
  | cons move rest ih =>
    obtain ⟨q, lo, hi⟩ := move
    cases q with
    | any =>
      simp only [quantifiedRun, quantified_block_exact, quantifierGate, Bool.or_eq_true, ih, game]
      constructor
      · rintro (lower | upper)
        · exact ⟨false, lower⟩
        · exact ⟨true, upper⟩
      · rintro ⟨bit, selected⟩
        cases bit
        · exact Or.inl selected
        · exact Or.inr selected
    | every =>
      simp only [quantifiedRun, quantified_block_exact, quantifierGate, Bool.and_eq_true, ih, game]
      constructor
      · rintro ⟨lower, upper⟩ bit
        cases bit
        · exact lower
        · exact upper
      · intro all
        exact ⟨all false, all true⟩

#print axioms run_exact
#print axioms positive_choices_iff
#print axioms quantified_run_iff

end PvsNP.ScheduledShiftSubsetSum

open PvsNP.ScheduledShiftSubsetSum

theorem solution (seed : ℤ → Bool) (moves : List (Bool × ℕ × ℕ)) (target : ℤ) :
    let applyBlock := fun (move : Bool × ℕ × ℕ) (state : (ℤ → Bool) × (ℤ → Bool)) =>
      let firstTick := fun (s : (ℤ → Bool) × (ℤ → Bool)) => (fun x => s.1 (x-1), s.2)
      let secondTick := fun (s : (ℤ → Bool) × (ℤ → Bool)) => (s.1, fun x => s.2 (x-1))
      let shifted := Nat.iterate secondTick move.2.2
        (Nat.iterate firstTick move.2.1 (state.1, state.1))
      ((fun x => if move.1 then shifted.1 x && shifted.2 x else shifted.1 x || shifted.2 x),
        fun _ : ℤ => false)
    let game := moves.foldr (fun (move : Bool × ℕ × ℕ) (tail : ℤ → Prop) x =>
      if move.1 then ∀ bit : Bool, tail (x - if bit then move.2.2 else move.2.1)
      else ∃ bit : Bool, tail (x - if bit then move.2.2 else move.2.1)) (fun x => seed x = true)
    (moves.foldr applyBlock (seed, fun _ => false)).1 target = true ↔ game target := by
  let decode := fun (move : Bool × ℕ × ℕ) =>
    (⟨if move.1 then Quantifier.every else Quantifier.any, move.2.1, move.2.2⟩ : Move)
  let applyBlock := fun (move : Bool × ℕ × ℕ) (state : Tracks Bool) =>
    let firstTick := fun (s : Tracks Bool) => (fun x => s.1 (x-1), s.2)
    let secondTick := fun (s : Tracks Bool) => (s.1, fun x => s.2 (x-1))
    let shifted := Nat.iterate secondTick move.2.2
      (Nat.iterate firstTick move.2.1 (state.1, state.1))
    ((fun x => if move.1 then shifted.1 x && shifted.2 x else shifted.1 x || shifted.2 x),
      fun _ : ℤ => false)
  let pick := fun (move : Bool × ℕ × ℕ) (tail : ℤ → Prop) x =>
    if move.1 then ∀ bit : Bool, tail (x - if bit then move.2.2 else move.2.1)
    else ∃ bit : Bool, tail (x - if bit then move.2.2 else move.2.1)
  change (moves.foldr applyBlock (seed, fun _ => false)).1 target = true ↔
    moves.foldr pick (fun x => seed x = true) target
  have configEq (script : List (Bool × ℕ × ℕ)) :
      script.foldr applyBlock (seed, fun _ => false) =
        quantifiedRun (seed, fun _ => false) (script.map decode) := by
    induction script with
    | nil => rfl
    | cons move rest ih =>
      simp only [List.foldr_cons, List.map_cons, quantifiedRun, ih]
      cases h : move.1 <;> simp [applyBlock, quantifiedBlock, quantifierGate, decode, h, copy] <;> rfl
  have gameEq (script : List (Bool × ℕ × ℕ)) :
      script.foldr pick (fun x => seed x = true) = game seed (script.map decode) := by
    induction script with
    | nil => rfl
    | cons move rest ih =>
      simp only [List.foldr_cons, List.map_cons, ih]
      cases h : move.1 <;> simp [pick, game, decode, h]
  rw [configEq, gameEq]
  exact quantified_run_iff seed (moves.map decode) target
