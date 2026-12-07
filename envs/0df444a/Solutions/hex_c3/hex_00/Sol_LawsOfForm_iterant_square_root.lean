-- Prove2me | solution 1 for LawsOfForm.iterant_square_root
-- status  : ACCEPTED   (prove)
-- author  : @FiniteUniverse
-- created : 2026-12-07T05:57:50.500891+00:00
-- url     : https://prove2.me/submissions/0f6eaffe-049d-4c8b-8496-68d48d05e823

import Definitions.hex_c9.hex_53.Def_LawsOfForm_Iterants

set_option autoImplicit false

open LawsOfForm

theorem solution :
    (∀ {R : Type} [Ring R] (x : R × R), iShift x = (-x.2, x.1) ∧ iShift (iShift x) = -x) ∧
    (∀ x : Bool × Bool, turnFirst (delay x) = (!x.2, x.1)) ∧
    (∀ x : Bool × Bool, turnFirst (delay (turnFirst (delay x))) = (!x.1, !x.2)) ∧
    (∀ x : Bool × Bool,
      turnFirst (delay (turnFirst (delay (turnFirst (delay (turnFirst (delay x))))))) = x) ∧
    (∀ x : Bool × Bool, turnFirst (delay x) ≠ x) ∧
    negDelay (true, false) = (true, false) ∧ negDelay (false, true) = (false, true) ∧
    (∀ x : Bool × Bool, negDelay x = x ↔ x.1 = !x.2) := by
  refine ⟨fun x => ⟨?_, ?_⟩, ?_, ?_, ?_, ?_, rfl, rfl, ?_⟩
  · simp [iShift, polarity, delay]
  · simp [iShift, polarity, delay, Prod.ext_iff]
  all_goals first
    | (rintro ⟨a, b⟩; cases a <;> cases b <;> decide)

#print axioms solution
