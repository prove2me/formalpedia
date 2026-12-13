-- Prove2me | solution 3 for CondExpCurvatureJump.popa_exact_specializations
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:42:44.391489+00:00
-- url     : https://prove2.me/submissions/a4c0de64-5c8c-4c2b-9290-b9f484027477

import Mathlib
import Definitions.hex_08.hex_2c.Def_CondExpCurvatureJump_9RBRVW

open CondExpCurvatureJump
theorem solution :
    (3 + 2 : Int) * 12 = 5 * (4 * 3) ∧
    (4 + 2 : Int) * 8 = 3 * (4 * 4) ∧
    (1 * 3 : Int) * 8 = 3 * (2 * 4) := by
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
