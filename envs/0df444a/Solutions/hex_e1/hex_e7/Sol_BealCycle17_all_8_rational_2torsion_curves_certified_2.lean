-- Prove2me | solution 2 for BealCycle17.all_8_rational_2torsion_curves_certified
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:18:26.758408+00:00
-- url     : https://prove2.me/submissions/fe3905dd-fb69-4156-9675-d200e384762f

import Mathlib
import Definitions.hex_b9.hex_4e.Def_BealCycle17_9C492S

set_option maxRecDepth 200000
set_option maxHeartbeats 4000000
open BealCycle17
theorem solution :
    isRat2Tor 0 (-1) 0 (-4) 4 1 0 = true ∧    -- 24a1
    isRat2Tor 0 0 0 0 1 (-1) 0 = true ∧       -- 36a1
    isRat2Tor 0 0 0 6 (-7) 1 0 = true ∧       -- 72a1
    isRat2Tor 0 1 0 (-2) 0 0 0 = true ∧       -- 96a1
    isRat2Tor 0 (-1) 0 (-33) 62 2 0 = true ∧  -- 100a1
    isRat2Tor 0 1 0 (-3) (-2) (-2) 0 = true ∧ -- 200b1
    isRat2Tor 0 0 0 3 0 0 0 = true ∧          -- 288a1
    isRat2Tor 0 0 0 27 0 0 0 = true := by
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
