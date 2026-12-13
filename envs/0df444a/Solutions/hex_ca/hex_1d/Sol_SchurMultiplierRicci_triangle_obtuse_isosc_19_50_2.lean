-- Prove2me | solution 2 for SchurMultiplierRicci.triangle_obtuse_isosc_19_50
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:14:49.645744+00:00
-- url     : https://prove2.me/submissions/870117d2-9d5a-4f2b-b436-e2f1c91598d1

import Mathlib
theorem solution :
    (50 + (-31) : Int) = 19 ∧
    19 * (50 * 19) < (50 * 50 + (-31) * (-31)) * 50 := by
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
