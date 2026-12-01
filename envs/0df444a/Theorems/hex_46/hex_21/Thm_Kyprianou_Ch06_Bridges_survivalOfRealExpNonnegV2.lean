-- Prove2me | Theorems.hex_46.hex_21.Thm_Kyprianou_Ch06_Bridges_survivalOfRealExpNonnegV2
-- name    : Kyprianou.Ch06.Bridges.survivalOfRealExpNonnegV2
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-01T01:24:05.623165+00:00
-- url     : https://prove2.me/theorems/46215f3a-2b98-58d5-a45b-81343a446db9
-- title:
--   Exponential survival values are nonnegative
-- statement:
--   Exponential survival probabilities are nonnegative extended-nonnegative numbers.
-- source:
--   Needed for Theorem 6.15 survival law: probabilities are valid ENNReal values.

import Definitions.hex_6b.hex_3b.Def_Kyprianou_Ch06_CanonicalExcursionMarksAndConfigurationV2
open MeasureTheory Filter
open scoped NNReal ENNReal
set_option autoImplicit false

open Kyprianou.Ch06

theorem Kyprianou.Ch06.Bridges.survivalOfRealExpNonnegV2
    (q t : Real) :
    0 ≤ ENNReal.ofReal (Real.exp (-q * t)) := by sorry
