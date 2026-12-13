-- Prove2me | solution 2 for Airr_812978.ym147_d4_multihit_and_transporter
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:16:52.472473+00:00
-- url     : https://prove2.me/submissions/397b3add-7e2b-4c0b-a3bf-71dd0c18f641

import Mathlib
theorem solution :
    -- 6 symmetric 2-step x_0-transporter paths on D_4; 6 nearest-neighbor parallel pairs on Z^4;
    -- ||2 e_T||^2 = 8 != 2 (no collinear triangle on D_4)
    Nat.beq (2 * 2 + 2 * 2) 8 = true ∧
    Nat.blt 2 8 = true ∧
    Nat.beq (2 * 3) 6 = true ∧
    Nat.beq (32 * 128) 4096 = true := by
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
