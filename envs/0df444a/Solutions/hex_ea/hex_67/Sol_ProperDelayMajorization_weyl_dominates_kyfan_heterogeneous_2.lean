-- Prove2me | solution 2 for ProperDelayMajorization.weyl_dominates_kyfan_heterogeneous
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:44:37.73305+00:00
-- url     : https://prove2.me/submissions/c97aa17b-7ef2-476c-b34b-3144cafcae0a

import Mathlib
import Definitions.hex_4d.hex_2c.Def_ProperDelayMajorization_9ZSVFM

open ProperDelayMajorization ProperDelayMajorization.GInt ProperDelayMajorization.Herm2 GInt Herm2
theorem solution :
    let gammaKF1 : Int := 1 - 1 - 0
    let gammaKF2 : Int := 2 - (1 + 0) - (0 + 0)
    let gammaW1 : Int := 1 - 0 - 0
    let gammaW2 : Int := (1 - 0 - 0) + (1 - 0 - 0)
    gammaKF1 < gammaW1 ∧ gammaKF2 < gammaW2 := by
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
