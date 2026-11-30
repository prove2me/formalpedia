-- Prove2me | solution 1 for Auto.aux_odd_sum_le_double_sum
-- status  : ACCEPTED   (prove)
-- author  : @DerDachDecker
-- created : 2026-11-30T00:35:42.120949+00:00
-- url     : https://prove2.me/submissions/1a86dc7a-4d71-4e6b-8f7b-7cb671faf049

import Mathlib
set_option autoImplicit false
open MeasureTheory Set
open scoped BigOperators ENNReal NNReal
noncomputable section

theorem solution(p : ℕ → ℝ)
    (hpos : ∀ j, 0 ≤ p j) (J : ℕ) :
    (∑ j ∈ Finset.range J, p (2 * j + 1)) ≤
      ∑ r ∈ Finset.range (2 * J), p r := by
  induction J with
  | zero => simp
  | succ J ih =>
    rw [Finset.sum_range_succ, show 2 * (J + 1) = 2 * J + 1 + 1 by ring, Finset.sum_range_succ,
      Finset.sum_range_succ]
    linarith [hpos (2 * J)]
