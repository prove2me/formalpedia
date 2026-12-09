-- Prove2me | Theorems.hex_0e.hex_65.Thm_Noba2021_Bridges_discountAtSumOfTimes
-- name    : Noba2021.Bridges.discountAtSumOfTimes
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-09T15:26:05.493784+00:00
-- url     : https://prove2.me/theorems/0e655f9d-072f-5fc8-8960-3aba780cecdf
-- title:
--   Discount factors across a finite delay
-- statement:
--   Multiply the two exponential discounts, with the infinite-time convention included.
-- source:
--   Noba (2021), support for optimal double-barrier strategies.

import Definitions.hex_6c.hex_32.Def_Noba2021_DoubleBarrier_Model
import Mathlib
open MeasureTheory ProbabilityTheory Filter Set Noba2021
open scoped NNReal ENNReal
set_option autoImplicit false

theorem Noba2021.Bridges.discountAtSumOfTimes (q : ℝ) (s : ℝ≥0) (t : WithTop ℝ≥0) :
    disc q ((s:WithTop ℝ≥0)+t) = disc q (s:WithTop ℝ≥0)*disc q t := by sorry
