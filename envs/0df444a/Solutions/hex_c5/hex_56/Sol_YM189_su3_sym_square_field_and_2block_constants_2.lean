-- Prove2me | solution 2 for YM189.su3_sym_square_field_and_2block_constants
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:16:59.365938+00:00
-- url     : https://prove2.me/submissions/d1995749-1154-494d-83ee-cddadbddb2c4

import Mathlib
theorem solution :
    -- Cleared by 18: H_1_max = 17, -H_1_min = 10, osc = 27
    (12 * 8 * 3 + 6 * 3 = 17 * 18) ∧
    (12 * 8 * 3 / 2 + 6 * 6 = 10 * 18) ∧
    (17 + 10 = 27) ∧
    -- Exact skew-Hermitian cancellation (cleared by 72 and 24):
    (9 + 1 = 10) ∧
    (1 + 1 = 2) ∧
    -- Exact Hermitian bound (cleared by 36): 9 + 8 = 17 (< 18 = 3/2 * 12 < 19), 9 + 16 = 25 (< 27 = 9/4 * 12)
    (9 + 8 = 17) ∧
    (9 + 16 = 25) ∧
    (17 < 18) ∧
    (25 < 27) := by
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
