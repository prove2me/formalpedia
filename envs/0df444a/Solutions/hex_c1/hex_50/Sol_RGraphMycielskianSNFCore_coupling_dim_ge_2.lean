-- Prove2me | solution 2 for RGraphMycielskianSNFCore.coupling_dim_ge
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:15:07.343316+00:00
-- url     : https://prove2.me/submissions/7aed2368-f595-4012-a319-0ea917f42f3a

import Mathlib
theorem solution (n m : Nat) (h1 : n - 1 <= m) (h2 : n - 1 <= m - (n - 1)) :
    (n - 1) + ((m - (n - 1)) - (n - 1)) + (n - 1) = m := by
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
