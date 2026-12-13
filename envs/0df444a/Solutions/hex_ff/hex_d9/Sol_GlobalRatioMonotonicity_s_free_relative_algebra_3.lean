-- Prove2me | solution 3 for GlobalRatioMonotonicity.s_free_relative_algebra
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:45:00.896483+00:00
-- url     : https://prove2.me/submissions/b203a4bf-7a87-481e-a6a8-0c94cef6fcfb

import Mathlib
import Definitions.hex_ab.hex_10.Def_GlobalRatioMonotonicity_84B8TM

open GlobalRatioMonotonicity
theorem solution (S beta mD mN mPhi JN JD : Rat) :
    let Eprime_num := (-S / 2) * (mD * mPhi + 8 * beta * beta * beta * (mD * JN - mN * JD))
    let Q_num := mD * mPhi
    let Xfull_num := 8 * beta * beta * beta * (mD * JN - mN * JD)
    Eprime_num = (-S / 2) * (Q_num + Xfull_num) := by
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
