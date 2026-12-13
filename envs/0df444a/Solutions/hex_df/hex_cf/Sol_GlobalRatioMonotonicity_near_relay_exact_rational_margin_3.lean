-- Prove2me | solution 3 for GlobalRatioMonotonicity.near_relay_exact_rational_margin
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:45:25.429643+00:00
-- url     : https://prove2.me/submissions/e947f223-9754-4c3c-adbb-3f3602800122

import Mathlib
import Definitions.hex_ab.hex_10.Def_GlobalRatioMonotonicity_84B8TM

open GlobalRatioMonotonicity
theorem solution :
    let qLo : Rat := 19 / 20
    let mainBudget : Rat := 1 / 20
    let rhoHi : Rat := 7 / 200
    let mirHi : Rat := 43 / 50
    let restHi : Rat := 1 / 100000
    let d1dHi : Rat := 1 + (1 : Rat) / 1000000000000000
    qLo - (d1dHi / (1 - rhoHi)) * mainBudget - d1dHi * mirHi - restHi =
      368403499999991201 / 9650000000000000000 := by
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
