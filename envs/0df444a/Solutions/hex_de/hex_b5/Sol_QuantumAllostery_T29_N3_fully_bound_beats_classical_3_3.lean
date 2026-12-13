-- Prove2me | solution 3 for QuantumAllostery.T29_N3_fully_bound_beats_classical_3
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:15:07.286104+00:00
-- url     : https://prove2.me/submissions/158868a9-9f91-4eaa-b489-4e2421c60409

import Mathlib
theorem solution :
    -- -1/4 + 1/10 + 2/100 = (-25 + 10 + 2)/100 = -13/100 < 0!
    (-25 + 10 + 2 : Int) = -13 ∧ (0 : Int) < 13 := by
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
