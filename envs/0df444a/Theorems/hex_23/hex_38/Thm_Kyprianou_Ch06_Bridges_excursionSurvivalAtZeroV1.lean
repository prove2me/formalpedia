-- Prove2me | Theorems.hex_23.hex_38.Thm_Kyprianou_Ch06_Bridges_excursionSurvivalAtZeroV1
-- name    : Kyprianou.Ch06.Bridges.excursionSurvivalAtZeroV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-01T02:34:11.260457+00:00
-- url     : https://prove2.me/theorems/2338fb8b-6dad-5d7b-a60b-c28253742866
-- title:
--   Exponential survival at zero is one
-- statement:
--   The exponential survival factor at local-time zero equals one. Isolates the base case P(0 < life) = 1 for surviving excursions in Theorem 6.15.
-- source:
--   Needed for stoppedRegenerativeExcursionMeasureCharacterisationV2 survival law at zero.

import Mathlib.Analysis.Complex.Exponential
import Mathlib.MeasureTheory.SetSemiring
open MeasureTheory Filter
open scoped NNReal ENNReal
set_option autoImplicit false

theorem Kyprianou.Ch06.Bridges.excursionSurvivalAtZeroV1 (q : Real) : ENNReal.ofReal (Real.exp (-q * ((0 : NNReal) : Real))) = 1 := by sorry
