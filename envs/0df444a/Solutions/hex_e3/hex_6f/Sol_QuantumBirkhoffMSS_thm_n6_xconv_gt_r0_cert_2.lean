-- Prove2me | solution 2 for QuantumBirkhoffMSS.thm_n6_xconv_gt_r0_cert
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:18:27.046374+00:00
-- url     : https://prove2.me/submissions/e16ff1fa-9a90-491b-9906-79cc1376f6d8

import Mathlib
import Definitions.hex_90.hex_f2.Def_QuantumBirkhoffMSS_8KFVAJ

open QuantumBirkhoffMSS
theorem solution :
    let u : Int × Int := (8, 2)
    isPosZSqrt 19 (evalPolyZSqrt 19 [1, -36, 450, -2400, 5400, -4320, 720] u) = true ∧
    isPosZSqrt 19 (evalPolyZSqrt 19 [6, -180, 1800, -7200, 10800, -4320] u) = true ∧
    isPosZSqrt 19 (evalPolyZSqrt 19 [30, -720, 5400, -14400, 10800] u) = true ∧
    isPosZSqrt 19 (evalPolyZSqrt 19 [120, -2160, 10800, -14400] u) = true ∧
    isPosZSqrt 19 (evalPolyZSqrt 19 [360, -4320, 10800] u) = true ∧
    isPosZSqrt 19 (evalPolyZSqrt 19 [720, -4320] u) = true := by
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
