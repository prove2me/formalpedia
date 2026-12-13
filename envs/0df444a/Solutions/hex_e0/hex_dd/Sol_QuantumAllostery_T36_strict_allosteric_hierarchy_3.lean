-- Prove2me | solution 3 for QuantumAllostery.T36_strict_allosteric_hierarchy
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:16:32.011197+00:00
-- url     : https://prove2.me/submissions/3c68aff9-7fa5-448d-89da-77a70ae5e828

import Mathlib
theorem solution :
    -- 4 - 2*sqrt(2) < 3 - sqrt(3)  (from 32 < 36)
    -- 3 - sqrt(3) < 4/3 <=> 5/3 < sqrt(3) <=> 25 < 27!
    (32 : Int) < 36 ∧ (25 : Int) < 27 ∧ (4 : Int) < 6 := by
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
