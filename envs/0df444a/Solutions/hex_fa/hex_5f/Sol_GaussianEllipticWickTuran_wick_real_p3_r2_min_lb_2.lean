-- Prove2me | solution 2 for GaussianEllipticWickTuran.wick_real_p3_r2_min_lb
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:46:16.016194+00:00
-- url     : https://prove2.me/submissions/34727650-b9e3-4f2c-8d5a-b496a4f5ea82

import Mathlib
import Definitions.hex_99.hex_e6.Def_GaussianEllipticWickTuran_9NCB4D

open GaussianEllipticWickTuran
theorem solution :
    let z0 : Int := 278; let z1 : Int := 279; let M : Int := 1000
    -- f'(z) = (-10/z^2 + 120 + 32z)/231
    120 * z0 * z0 * M + 32 * z0 * z0 * z0 < 10 * M * M * M ∧
    10 * M * M * M < 120 * z1 * z1 * M + 32 * z1 * z1 * z1 ∧
    let fz0_num : Int := 10 * M * M * M * z0 + 90 * M * M * z0 * z0 + 120 * M * z0 * z0 * z0 + 16 * z0 * z0 * z0 * z0
    let df_step : Int := -10 * M * M * M + 120 * M * z0 * z0 + 32 * z0 * z0 * z0
    6950 * 231 * z0 * z0 * M < (fz0_num + df_step) * 10 := by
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
