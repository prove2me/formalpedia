-- Prove2me | solution 1 for WindTurbineReversalV2.sq_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-10T20:03:47.116918+00:00
-- url     : https://prove2.me/submissions/8af7d440-6b3a-429e-a64b-2258cd2e6ad3

import Definitions.hex_ba.hex_35.Def_WindTurbineReversalV2_8K2RSY

open WindTurbineReversalV2

theorem solution (x : Int) : 0 ≤ x * x := by
  rcases Int.le_total 0 x with h | h
  · exact Int.mul_nonneg h h
  · exact Int.mul_nonneg_of_nonpos_of_nonpos h h
