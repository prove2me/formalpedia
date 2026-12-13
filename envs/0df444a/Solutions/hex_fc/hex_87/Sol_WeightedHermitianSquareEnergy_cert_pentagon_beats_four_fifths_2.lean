-- Prove2me | solution 2 for WeightedHermitianSquareEnergy.cert_pentagon_beats_four_fifths
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:15:04.343062+00:00
-- url     : https://prove2.me/submissions/13a29669-df50-49fa-b7f4-d6980a248045

import Mathlib
theorem solution :
    (20 > 16) ∧ ((894425 : Nat) ^ 2 * 5 < 4 * 1000000 ^ 2 ∧ 4 * 1000000 ^ 2 < (894435 : Nat) ^ 2 * 5) := by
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
