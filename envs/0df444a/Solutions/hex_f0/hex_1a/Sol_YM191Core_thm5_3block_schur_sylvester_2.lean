-- Prove2me | solution 2 for YM191Core.thm5_3block_schur_sylvester
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:15:14.080179+00:00
-- url     : https://prove2.me/submissions/2c268828-defc-47b3-8d01-5e49ce86d25f

import Mathlib
theorem solution (d1 d2 d3 b12sq b23sq : Nat)
    (hdet : d3 * b12sq + d1 * b23sq + 1 ≤ d1 * d2 * d3) :
    d3 * b12sq + 1 ≤ d1 * d2 * d3 := by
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
