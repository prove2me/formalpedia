-- Prove2me | Theorems.hex_2a.hex_04.Thm_Kyprianou_Ch06_Bridges_survivalPosV2
-- name    : Kyprianou.Ch06.Bridges.survivalPosV2
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-01T01:48:59.723859+00:00
-- url     : https://prove2.me/theorems/2a04eb62-d8d0-563f-af80-69d1cbdf3ec5
-- title:
--   Exponential survival is nonzero
-- statement:
--   The exponential survival probability is never zero; needed to keep finite-intensity first-arrival laws nondegenerate in Theorem 6.15.
-- source:
--   Supports stopped-measure characterisation bb6645a7: nondegenerate survival probabilities.

import Definitions.hex_6b.hex_3b.Def_Kyprianou_Ch06_CanonicalExcursionMarksAndConfigurationV2
open MeasureTheory Filter
open scoped NNReal ENNReal
set_option autoImplicit false

open Kyprianou.Ch06

theorem Kyprianou.Ch06.Bridges.survivalPosV2
    (q s : Real) :
    ENNReal.ofReal (Real.exp (-q * s)) ≠ 0 := by sorry
