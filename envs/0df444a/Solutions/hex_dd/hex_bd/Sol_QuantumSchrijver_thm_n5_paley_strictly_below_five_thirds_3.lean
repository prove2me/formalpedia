-- Prove2me | solution 3 for QuantumSchrijver.thm_n5_paley_strictly_below_five_thirds
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:15:14.943822+00:00
-- url     : https://prove2.me/submissions/26b09093-f329-488b-ad92-78ab1cf843b6

import Mathlib
theorem solution :
    let pf : Int := 1 * 1 - 1 * 1 + (-1) * 1
    pf = -1 ∧
    (256 : Int) + 160 + 5 = 421 ∧
    (421 : Int) * 3 < 5 * 256 := by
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
