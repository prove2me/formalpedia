-- Prove2me | Theorems.hex_47.hex_c7.Thm_Kyprianou_Ch06_Bridges_expSurvivalPosV2
-- name    : Kyprianou.Ch06.Bridges.expSurvivalPosV2
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-01T04:10:39.196235+00:00
-- url     : https://prove2.me/theorems/47c70440-2279-50f9-ac52-d417fb42ba7c
-- title:
--   Exponential survival is positive
-- statement:
--   The exponential survival function is strictly positive. Needed for strict-tail conditioning in Theorem 6.15.
-- source:
--   Kyprianou (2006), Theorem 6.15, survival positivity; supporting lemma for stoppedRegenerativeExcursionMeasureCharacterisationV2.

import Mathlib.Analysis.Complex.Exponential
import Mathlib.MeasureTheory.SetSemiring
open MeasureTheory Filter
open scoped NNReal ENNReal
set_option autoImplicit false

theorem Kyprianou.Ch06.Bridges.expSurvivalPosV2
    (q t : Real) :
    0 < ENNReal.ofReal (Real.exp (-q * t)) := by sorry
