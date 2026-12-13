-- Prove2me | solution 2 for YM198.thm4_su14_higher_tensor_dims_casimirs_exact
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:16:53.92298+00:00
-- url     : https://prove2.me/submissions/2da69233-c07a-44cb-9651-e8ff5707e9f0

import Mathlib
theorem solution :
    (14 * 14 * 15 * 13 / 12 = 3185) ∧
    (14 * 16 * 15 * 13 / 8 = 5460) ∧
    (105 * 105 - 196 = 10829) ∧
    (364 * 91 - 91 * 14 = 31850) ∧
    (2002 * 14 - 1001 = 27027) ∧
    (2002 * 14 - 3003 = 25025) ∧
    (364 * 364 - 91 * 91 = 124215) ∧
    (3003 * 14 - 2002 = 40040) ∧
    (3003 * 14 - 3432 = 38610) ∧
    (7 * 14 * 14 - 30 * 14 - 25 = 927) := by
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
