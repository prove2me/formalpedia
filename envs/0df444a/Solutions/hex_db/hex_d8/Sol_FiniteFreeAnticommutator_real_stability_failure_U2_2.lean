-- Prove2me | solution 2 for FiniteFreeAnticommutator.real_stability_failure_U2
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:16:45.781738+00:00
-- url     : https://prove2.me/submissions/50c9233e-0ffa-43fc-94d2-7040688b52b7

import Mathlib
theorem solution :
    let im_w1 : Int := 35
    let im_w2 : Int := 11
    let im_x  : Int := 2
    im_w1 > 0 ∧ im_w2 > 0 ∧ im_x > 0 ∧
    6 * (-(im_x * im_x)) + 6 * (-(im_w1 + im_w2) * im_x) - (-(im_w1 - im_w2) * (im_w1 - im_w2)) = 0 := by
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
