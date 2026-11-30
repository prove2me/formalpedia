-- Prove2me | solution 1 for IDPDilation.theorem_21_shared_bound
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T22:21:27.974158+00:00
-- url     : https://prove2.me/submissions/ba70b0e2-613c-497d-a638-212a689efd83

import Mathlib

theorem solution {k nR : ℕ} (Y : Matrix (Fin k) (Fin nR) ℝ) (uR : Fin nR → ℝ)
    (ustar : ℝ) (hustar : ∀ i, ∑ j, |Y i j| * uR j ≤ ustar)
    (x : Fin nR → ℝ) (h0 : 0 ≤ x) (hu : x ≤ uR) :
    ∀ i, |Y.mulVec x i| ≤ ustar := by
  intro i
  refine le_trans ?_ (hustar i)
  unfold Matrix.mulVec dotProduct
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
  rw [abs_mul, abs_of_nonneg (h0 j)]
  exact mul_le_mul_of_nonneg_left (hu j) (abs_nonneg _)
