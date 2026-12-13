-- Prove2me | solution 2 for GaussianEllipticWickTuran.wick_quaternionic_p3_r2_k3_ceiling
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:46:20.721349+00:00
-- url     : https://prove2.me/submissions/ba042cf4-0e71-4148-b865-de848680b231

import Mathlib
import Definitions.hex_99.hex_e6.Def_GaussianEllipticWickTuran_9NCB4D

open GaussianEllipticWickTuran
theorem solution :
    let z0 : Int := 768; let z1 : Int := 769; let M : Int := 1000
    12 * z0 * z0 * M + 2 * z0 * z0 * z0 < 8 * M * M * M ∧
    8 * M * M * M < 12 * z1 * z1 * M + 2 * z1 * z1 * z1 ∧
    let fz0_num : Int := 8 * M * M * M * z0 + 18 * M * M * z0 * z0 + 12 * M * z0 * z0 * z0 + z0 * z0 * z0 * z0
    let df_step : Int := -8 * M * M * M + 12 * M * z0 * z0 + 2 * z0 * z0 * z0
    109207 * 35 * z0 * z0 * 10 < fz0_num + df_step ∧
    (4 * 3 + 31 : Int) * 100000 * 10000 < 6212 * (109207 * 35 + 31 * 100000) ∧
    6212 * 25 < 16 * 10000 := by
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
