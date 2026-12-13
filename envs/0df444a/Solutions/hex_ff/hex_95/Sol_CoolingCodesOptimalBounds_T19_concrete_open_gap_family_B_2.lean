-- Prove2me | solution 2 for CoolingCodesOptimalBounds.T19_concrete_open_gap_family_B
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:45:55.836399+00:00
-- url     : https://prove2.me/submissions/72552ee8-a1e6-449b-87e6-44897c568a84

import Mathlib
import Definitions.hex_fe.hex_ce.Def_CoolingCodesCert_8QF96M

open CoolingCodesOptimalBounds
theorem solution :
    zClosedForm 8 8 = 1 ∧ 8 - 3 ≤ 7 ∧ 7 < (8 - 3) * ((8 - 2) / 3) - 1 ∧
    zClosedForm 9 9 = 1 ∧ 9 - 3 ≤ 8 ∧ 8 < (9 - 3) * ((9 - 2) / 3) - 1 ∧
    zClosedForm 10 10 = 1 ∧ 10 - 3 ≤ 9 ∧ 9 < (10 - 3) * ((10 - 2) / 3) - 1 ∧
    zClosedForm 11 11 = 1 ∧ 11 - 3 ≤ 10 ∧ 10 < (11 - 3) * ((11 - 2) / 3) - 1 ∧
    zClosedForm 11 22 = 2 ∧ 11 - 3 ≤ 21 ∧ 21 < (11 - 3) * ((11 - 2) / 3) - 1 := by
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
