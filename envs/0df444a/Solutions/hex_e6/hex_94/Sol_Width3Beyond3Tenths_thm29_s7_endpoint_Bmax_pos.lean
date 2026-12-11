-- Prove2me | solution 1 for Width3Beyond3Tenths.thm29_s7_endpoint_Bmax_pos
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-11T09:27:30.036407+00:00
-- url     : https://prove2.me/submissions/78972e7e-bbd7-47b4-a9f4-69eb46447655

import Definitions.hex_fe.hex_04.Def_Width3Beyond3Tenths_8TNSXG
import Mathlib.Tactic

open Width3Beyond3Tenths
theorem solution (S d q : Int) (hS : 0 < S) (hq0 : 0 ≤ q) (hqd : q ≤ d) (hd : 10000 * d ≤ 3045 * S) :
    0 < (2 * S - 5 * d + q) * (S - q + d) - 2 * d * (S - q) := by
  have hd0 : 0 ≤ d := by linarith
  nlinarith [mul_nonneg hd0 hq0, mul_nonneg hS.le hq0, mul_nonneg hd0 hd0, mul_nonneg hS.le hd0, mul_nonneg (by linarith : (0:Int) ≤ 3045 * S - 10000 * d) hS.le, mul_nonneg (by linarith : (0:Int) ≤ 3045 * S - 10000 * d) hq0, mul_nonneg (by linarith : (0:Int) ≤ 3045 * S - 10000 * d) hd0, mul_pos hS hS]
