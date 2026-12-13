-- Prove2me | solution 2 for GromovDistanceSNFCore.odd_cycle_interior_odd
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:14:51.783482+00:00
-- url     : https://prove2.me/submissions/cffb3360-1fbb-4df0-b44f-f359bd47b26a

import Mathlib
theorem solution (k t : Nat) (ht1 : 1 <= t) (htk : t <= k) :
    (t - 1) + 2 * (k + 1 - t) + t = 2 * k + 1 := by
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
