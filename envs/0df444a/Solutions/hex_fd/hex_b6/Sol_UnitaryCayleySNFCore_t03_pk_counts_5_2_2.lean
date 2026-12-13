-- Prove2me | solution 2 for UnitaryCayleySNFCore.t03_pk_counts_5_2
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:14:31.058899+00:00
-- url     : https://prove2.me/submissions/05cb3012-0ade-4c7b-b93e-11fa3fa75839

import Mathlib
theorem solution : 4 + 17 + 3 + 1 = 25 ∧ 2 * (5 - 2) = 6 ∧ 3 * (6 * 5 - 2) = 84 := by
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
