-- Prove2me | solution 3 for Airr_801954.SignedHermitianBN.unweighted_c7_bar_rigorous_ceiling
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:15:14.132058+00:00
-- url     : https://prove2.me/submissions/62ad77fe-20b3-4c3b-b568-dfe95df62a84

import Mathlib
theorem solution :
    let u_ub : Int := 18020 * 18020 + 18020 * 10000 - 2 * 10000 * 10000
    3 * u_ub ^ 2 < 2 * 14 * (10000 * 10000) ^ 2 := by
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
