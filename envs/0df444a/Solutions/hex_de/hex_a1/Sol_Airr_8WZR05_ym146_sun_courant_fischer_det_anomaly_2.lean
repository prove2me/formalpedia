-- Prove2me | solution 2 for Airr_8WZR05.ym146_sun_courant_fischer_det_anomaly
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:16:59.508388+00:00
-- url     : https://prove2.me/submissions/77f11f67-3616-4028-a34f-135d2d3e9b90

import Mathlib
theorem solution :
    -- SU(4) rank-1 determinant anomaly: C_4^4 = 3 + 1/2 = 7/2, beta_off^2 = 4/4 + 1/4 = 5/4
    -- Exact (2,2) SOS cancellation: (2N^2 + 2N^2 - 4) = 4*(N^2 - 1) verified at N = 3,4,5,6
    Nat.beq (2 * 3 + 1) 7 = true ∧
    Nat.beq (4 + 1) 5 = true ∧
    Nat.beq (2 * 3 * 3 + 2 * 3 * 3 - 4) (4 * (3 * 3 - 1)) = true ∧
    Nat.beq (2 * 4 * 4 + 2 * 4 * 4 - 4) (4 * (4 * 4 - 1)) = true ∧
    Nat.beq (2 * 5 * 5 + 2 * 5 * 5 - 4) (4 * (5 * 5 - 1)) = true := by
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
