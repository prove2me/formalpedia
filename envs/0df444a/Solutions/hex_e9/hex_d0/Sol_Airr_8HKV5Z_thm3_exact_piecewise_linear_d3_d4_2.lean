-- Prove2me | solution 2 for Airr_8HKV5Z.thm3_exact_piecewise_linear_d3_d4
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:16:46.32431+00:00
-- url     : https://prove2.me/submissions/3665879f-c0bd-4bac-ba55-ed3c0cf81355

import Mathlib
theorem solution :
    (1030 + 24 * 6 = 1174) ∧
    (1030 + 24 * 3 = 1102) ∧
    (1030 + 24 * 1 = 1054) ∧
    (1030 + 48 * 1 = 1078) ∧
    (1030 + 48 * 3 = 1174) ∧
    (1030 + 48 * 6 = 1318) ∧
    (698 + 15 * 6 = 788) ∧
    (698 + 27 * 6 = 860) := by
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
