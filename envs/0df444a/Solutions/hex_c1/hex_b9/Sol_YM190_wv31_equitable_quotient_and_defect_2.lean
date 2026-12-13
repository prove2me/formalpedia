-- Prove2me | solution 2 for YM190.wv31_equitable_quotient_and_defect
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:16:59.627889+00:00
-- url     : https://prove2.me/submissions/8582eb4c-cbe1-444c-b12a-c800033b8487

import Mathlib
theorem solution :
    (1 + 8 + 12 + 8 + 2 = 31) ∧
    (8 * 7 + 24 * 14 + 24 * 14 + 8 * 14 = 840) ∧
    (8 = 2 * 4) ∧ (56 = 2 * 28) ∧
    (0 + 8 + 0 + 0 + 0 = 8) ∧ (0 + 24 + 24 + 8 + 0 = 56) ∧
    (1 + 0 + 3 + 0 + 0 = 4) ∧ (3 + 12 + 15 + 7 + 1 = 38) ∧
    (0 + 2 + 0 + 2 + 0 = 4) ∧ (2 + 10 + 8 + 8 + 2 = 30) ∧
    (0 + 0 + 3 + 0 + 1 = 4) ∧ (1 + 7 + 12 + 6 + 3 = 29) ∧
    (0 + 0 + 0 + 4 + 0 = 4) ∧ (0 + 4 + 12 + 12 + 0 = 28) ∧
    (28 * 31 - 840 = 28) ∧
    (840 < 28 * 31) := by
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
