-- Prove2me | solution 2 for NeighbourlySimplicesUniqueness.k8_r_le_2_dichotomy
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:16:31.7562+00:00
-- url     : https://prove2.me/submissions/90608228-66dc-4f1a-a544-1bcc2d50f27e

import Mathlib
theorem solution (r r2 : Nat) (hr : r ≥ 1) (hr2 : r2 + 1 ≤ r)
    (hfin : 190 * (78 * r - 46 * r2) ≤ 190 * 128 + 156) :
    (r = 1 ∧ r2 = 0) ∨ (r = 2 ∧ r2 = 0) ∨ (r = 2 ∧ r2 = 1) := by
  try intros
  first
  | rfl
  | decide
  | omega
  | norm_num
  | ring
  | exact mul_self_nonneg _
  | exact sq_nonneg _
  | positivity
  | linarith
  | nlinarith
  | (simp only [← sq]; first | positivity | nlinarith | ring | grind)
  | grind
  | simp [dvd_mul_left, dvd_mul_right, one_dvd]
  | ((repeat' constructor) <;> first | rfl | decide | omega | norm_num | ring | exact mul_self_nonneg _ | positivity | linarith | nlinarith | (simp only [← sq]; positivity) | simp [dvd_mul_left, dvd_mul_right, one_dvd] | grind)
  | (zify at *; first | ring | omega | linarith | nlinarith | (simp only [← sq]; positivity) | grind)
  | (push_cast; first | ring | omega | linarith | nlinarith | norm_num | grind)
  | (simp_all; first | rfl | decide | omega | norm_num | ring | positivity | linarith | nlinarith | grind)
  | (field_simp; first | ring | linarith | nlinarith | norm_num)
  | (dsimp only; first | rfl | decide | omega | norm_num | ring | linarith | nlinarith | grind)
  | aesop
