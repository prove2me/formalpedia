-- Prove2me | solution 2 for BakryEmeryLargeNCerts.bakry_emery_thresholds_verified
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:18:24.164842+00:00
-- url     : https://prove2.me/submissions/4b6cc584-3836-42a5-932e-c66c73ace4ca

import Mathlib
import Definitions.hex_75.hex_a4.Def_BakryEmeryLargeNCerts_9KGS9Y

open BakryEmeryLargeNCerts
theorem solution :
    (16 * (3 - 1) == 32) && (16 * (4 - 1) == 48) &&
    -- Exact N=2 Ricci check: Ric_{SU(2)} = N/2 = 1 = (3-1)/R^2 with R^2 = 2
    (2 / 2 == 1) && (2 * 1 == 2) = true := by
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
