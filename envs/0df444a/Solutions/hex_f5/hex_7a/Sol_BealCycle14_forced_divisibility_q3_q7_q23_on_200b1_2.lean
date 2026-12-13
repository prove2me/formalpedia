-- Prove2me | solution 2 for BealCycle14.forced_divisibility_q3_q7_q23_on_200b1
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:18:25.242624+00:00
-- url     : https://prove2.me/submissions/56d11b13-4cff-4618-b0e0-a7d09e2cd01d

import Mathlib
import Definitions.hex_fb.hex_26.Def_BealCycle14_94SV37

set_option maxRecDepth 200000
set_option maxHeartbeats 4000000
open BealCycle14
theorem solution :
    ap200b1 3 = -2 ∧ ap200b1 7 = -2 ∧ ap200b1 23 = 2 ∧
    checkForcedDivisibilityQ 3 5 = true ∧
    checkForcedDivisibilityQ 7 5 = true ∧
    checkForcedDivisibilityQ 23 13 = true ∧
    4 * 3 = 12 ∧ 4 * 3 * 7 = 84 ∧ 4 * 3 * 7 * 23 = 1932 := by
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
