-- Prove2me | solution 3 for Airr_801954.SignedHermitianBN.wagner_m8_rank3_below_5338
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:15:04.848347+00:00
-- url     : https://prove2.me/submissions/da0c55e4-1c0b-422b-8e54-804eeffe88d7

import Mathlib
theorem solution :
    let lhs : Int := 25 * 10000 ^ 2 - (16 * 5338 - 7 * 10000) ^ 2
    lhs ^ 2 < 512 * (10000 : Int) ^ 4 := by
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
