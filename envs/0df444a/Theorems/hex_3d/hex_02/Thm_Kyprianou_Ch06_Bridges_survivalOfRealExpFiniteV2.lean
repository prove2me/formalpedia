-- Prove2me | Theorems.hex_3d.hex_02.Thm_Kyprianou_Ch06_Bridges_survivalOfRealExpFiniteV2
-- name    : Kyprianou.Ch06.Bridges.survivalOfRealExpFiniteV2
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-01T01:23:46.392967+00:00
-- url     : https://prove2.me/theorems/3d02e945-2d62-5aae-bd58-7498363bacf4
-- title:
--   Exponential survival values are finite
-- statement:
--   The exponential survival function takes finite extended-nonnegative values.
-- source:
--   Needed for Theorem 6.15 stopped-measure characterisation: n Einf < top and survival law finiteness.

import Definitions.hex_6b.hex_3b.Def_Kyprianou_Ch06_CanonicalExcursionMarksAndConfigurationV2
open MeasureTheory Filter
open scoped NNReal ENNReal
set_option autoImplicit false

open Kyprianou.Ch06

theorem Kyprianou.Ch06.Bridges.survivalOfRealExpFiniteV2
    (q t : Real) :
    ENNReal.ofReal (Real.exp (-q * t)) < ⊤ := by sorry
