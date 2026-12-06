-- Prove2me | solution 1 for PvsNP.binary_constant_addend_run_single_carry_switch
-- status  : ACCEPTED   (prove)
-- author  : @Jie Luo
-- created : 2026-12-05T18:39:06.247386+00:00
-- url     : https://prove2.me/submissions/10cd82c7-6360-4b95-91c1-7468da31f599

import Mathlib

set_option autoImplicit false

namespace PvsNP.MixedOrderConstantCarry

/-- Add a fixed repeated digit to a word in least-significant-first order.
The result is the outgoing carry and the produced word. -/
def addRun (constant : Bool) (carry : Bool) : List Bool → Bool × List Bool
  | [] => (carry, [])
  | input :: rest =>
    if carry = constant then
      let tail := addRun constant carry rest
      (tail.1, input :: tail.2)
    else
      let tail := addRun constant input rest
      (tail.1, (!input) :: tail.2)

theorem settled_run (constant : Bool) (word : List Bool) :
    addRun constant constant word = (constant, word) := by
  induction word with
  | nil => rfl
  | cons a w ih => simp [addRun, ih]

theorem switch_run (constant : Bool) (before : ℕ) (rest : List Bool) :
    addRun constant (!constant) (List.replicate before (!constant) ++ constant :: rest) =
      (constant, List.replicate before constant ++ (!constant) :: rest) := by
  induction before with
  | zero => cases constant <;> simp [addRun, settled_run]
  | succ n ih =>
      cases constant with
      | false =>
        simp only [Bool.not_false] at ih
        simp [List.replicate_succ, addRun, ih]
      | true =>
        simp only [Bool.not_true] at ih
        simp [List.replicate_succ, addRun, ih]

theorem no_switch_run (constant : Bool) (length : ℕ) :
    addRun constant (!constant) (List.replicate length (!constant)) =
      ((!constant), List.replicate length constant) := by
  induction length with
  | zero => rfl
  | succ n ih =>
      cases constant with
      | false =>
        simp only [Bool.not_false] at ih
        simp [List.replicate_succ, addRun, ih]
      | true =>
        simp only [Bool.not_true] at ih
        simp [List.replicate_succ, addRun, ih]

/-- Once the incoming carry differs from the constant digit, every input
has either a first switch or a homogeneous run with no switch. -/
theorem split_input_at_switch (constant : Bool) (word : List Bool) :
    word = List.replicate word.length (!constant) ∨
      ∃ n rest, word = List.replicate n (!constant) ++ constant :: rest := by
  induction word with
  | nil => exact Or.inl rfl
  | cons a word ih =>
    by_cases same : a = constant
    · subst a
      exact Or.inr ⟨0, word, rfl⟩
    · have flip : a = !constant := by
        cases a <;> cases constant <;> simp_all
      rcases ih with none | ⟨n, rest, switch⟩
      · left
        rw [List.length_cons, List.replicate_succ, flip, ← none]
      · right
        refine ⟨n + 1, rest, ?_⟩
        rw [List.replicate_succ, List.cons_append, ← switch, flip]

end PvsNP.MixedOrderConstantCarry

theorem solution (digit : Bool) (steps : ℕ) (rest : List Bool) :
    let layer := fun (input : Bool) (tail : Bool → Bool × List Bool) (carry : Bool) =>
      if carry = digit then
        let result := tail carry
        (result.1, input :: result.2)
      else
        let result := tail input
        (result.1, (!input) :: result.2)
    let run := fun inputs : List Bool => inputs.foldr layer (fun carry => (carry, []))
    run (List.replicate steps (!digit) ++ digit :: rest) (!digit) =
      (digit, List.replicate steps digit ++ (!digit) :: rest) ∧
    run (List.replicate steps (!digit)) (!digit) =
      ((!digit), List.replicate steps digit) := by
  let layer := fun (input : Bool) (tail : Bool → Bool × List Bool) (carry : Bool) =>
    if carry = digit then
      let result := tail carry
      (result.1, input :: result.2)
    else
      let result := tail input
      (result.1, (!input) :: result.2)
  have check (inputs : List Bool) (carry : Bool) :
      inputs.foldr layer (fun c => (c, [])) carry =
        PvsNP.MixedOrderConstantCarry.addRun digit carry inputs := by
    induction inputs generalizing carry with
    | nil => rfl
    | cons x rest ih =>
      simp only [List.foldr_cons, layer, PvsNP.MixedOrderConstantCarry.addRun, ih]
  change (List.replicate steps (!digit) ++ digit :: rest).foldr layer
      (fun carry => (carry, [])) (!digit) = (digit, List.replicate steps digit ++ (!digit) :: rest) ∧
    (List.replicate steps (!digit)).foldr layer (fun carry => (carry, [])) (!digit) =
      ((!digit), List.replicate steps digit)
  rw [check, check]
  exact ⟨PvsNP.MixedOrderConstantCarry.switch_run digit steps rest,
    PvsNP.MixedOrderConstantCarry.no_switch_run digit steps⟩
