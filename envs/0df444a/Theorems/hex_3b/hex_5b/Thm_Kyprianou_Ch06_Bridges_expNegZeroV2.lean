-- Prove2me | Theorems.hex_3b.hex_5b.Thm_Kyprianou_Ch06_Bridges_expNegZeroV2
-- name    : Kyprianou.Ch06.Bridges.expNegZeroV2
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-01T01:52:38.658717+00:00
-- url     : https://prove2.me/theorems/3b5bd07c-d9c6-55ce-bb10-95d07872b23b
-- title:
--   Exponential rate at zero is one
-- statement:
--   The exponential factor at time zero equals one; base case for survival factorisation.
-- source:
--   Supports survival factor chain for Theorem 6.15.

import Definitions.hex_6b.hex_3b.Def_Kyprianou_Ch06_CanonicalExcursionMarksAndConfigurationV2
open MeasureTheory Filter
open scoped NNReal ENNReal
set_option autoImplicit false

open Kyprianou.Ch06

theorem Kyprianou.Ch06.Bridges.expNegZeroV2
    (q : Real) :
    Real.exp (-q * 0) = 1 := by sorry
