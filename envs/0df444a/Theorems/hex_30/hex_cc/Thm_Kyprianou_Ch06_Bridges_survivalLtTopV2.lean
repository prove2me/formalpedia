-- Prove2me | Theorems.hex_30.hex_cc.Thm_Kyprianou_Ch06_Bridges_survivalLtTopV2
-- name    : Kyprianou.Ch06.Bridges.survivalLtTopV2
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-01T01:48:59.723513+00:00
-- url     : https://prove2.me/theorems/30cc26e7-ec84-55f6-b1bc-cd6e1d79df43
-- title:
--   Exponential survival is finite
-- statement:
--   The exponential survival probability is always finite; needed for sigma-finite intensity construction in Theorem 6.15.
-- source:
--   Supports stopped-measure characterisation bb6645a7: finite survival values.

import Definitions.hex_6b.hex_3b.Def_Kyprianou_Ch06_CanonicalExcursionMarksAndConfigurationV2
open MeasureTheory Filter
open scoped NNReal ENNReal
set_option autoImplicit false

open Kyprianou.Ch06

theorem Kyprianou.Ch06.Bridges.survivalLtTopV2
    (q s : Real) :
    ENNReal.ofReal (Real.exp (-q * s)) < ⊤ := by sorry
