-- Prove2me | solution 2 for IndepPolyCollapseCore.polyBipB1_matches_closed_form_small
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:42:52.737753+00:00
-- url     : https://prove2.me/submissions/9c094cee-3129-4a16-859e-b44affc748b9

import Mathlib
import Definitions.hex_21.hex_ab.Def_IndepPolyCollapseCore_9NX98X

open IndepPolyCollapseCore
theorem solution :
    coeffAt (polyBipB1 7 5) 4 = (coeffBipB1 7 5 4 : Int) ∧
    coeffAt (polyBipB1 7 5) 6 = (coeffBipB1 7 5 6 : Int) := by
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
