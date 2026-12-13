-- Prove2me | solution 2 for GaussianEllipticWickTuran.wick_real_p3_r2_k5_k6_ceilings
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:45:26.056633+00:00
-- url     : https://prove2.me/submissions/046a4039-7ea1-4a4c-ad1d-9e5491cca052

import Mathlib
import Definitions.hex_99.hex_e6.Def_GaussianEllipticWickTuran_9NCB4D

open GaussianEllipticWickTuran
theorem solution :
    -- beta * (6950/10000) > 5*k/231 + (226/231)*(1 - beta)
    -- Clear denom 231 * 10000^2: B * (6950*231 + 226*10000) > (5*k + 226) * 10000^2
    let lhs_coeff : Int := 6950 * 231 + 226 * 10000
    (5 * 5 + 226 : Int) * 10000 * 10000 < 6494 * lhs_coeff ∧
    (5 * 6 + 226 : Int) * 10000 * 10000 < 6623 * lhs_coeff ∧
    6623 * 3 < 2 * 10000 := by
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
