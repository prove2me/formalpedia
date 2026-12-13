-- Prove2me | solution 1 for BigOSpeedrun.PrimitiveRoots.no_dyadic_bound_for_four
-- status  : ACCEPTED   (prove)
-- author  : @Max Petersen
-- created : 2026-12-13T19:03:11.777169+00:00
-- url     : https://prove2.me/submissions/eab4e5b0-0b71-43ed-867b-c681d62da42f

import Definitions.hex_b5.hex_2e.Def_PSubmissionControls2
import Mathlib.Tactic
set_option autoImplicit false
open Filter
open scoped Classical Topology
open BigOSpeedrun.PrimitiveRoots

/-- Removing the square exclusion would require a positive lower bound for base 4. -/
theorem solution (a : ℚ) :
    ¬ ∃ c X : ℝ, 0 < c ∧ 2 ≤ X ∧ ∀ x : ℝ, X ≤ x →
      c * x / Real.log x ^ (a : ℝ) ≤ ((openPrimes 4 x).card : ℝ) := by
  rintro ⟨c, X, hc, hX, h⟩
  have hEmpty : openPrimes 4 X = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro p hp
    obtain ⟨hlo, _, hgood⟩ := (mem_openPrimes (by linarith : 0 ≤ X)).1 hp
    exact four_not_good (by exact_mod_cast hX.trans_lt hlo) hgood
  have hpos : 0 < c * X / Real.log X ^ (a : ℝ) :=
    div_pos (mul_pos hc (by linarith)) (Real.rpow_pos_of_pos (Real.log_pos (by linarith)) _)
  have hle := h X le_rfl
  simp [hEmpty] at hle
  linarith

