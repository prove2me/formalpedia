-- Prove2me | solution 2 for BarnardSteinerbergerSharp.indicator_lt_parabola_lt_exact
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:14:56.531178+00:00
-- url     : https://prove2.me/submissions/e4c5fea0-94d6-4563-adb2-ac6b76df0e60

import Mathlib
theorem solution :
    (16 : Int) * 10240 < 6627 * 27 ∧
    (6627 : Int) * 10000 * 10000 < 8055 * 8055 * 10240 := by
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
