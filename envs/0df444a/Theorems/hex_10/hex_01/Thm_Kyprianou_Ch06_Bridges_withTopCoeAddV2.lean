-- Prove2me | Theorems.hex_10.hex_01.Thm_Kyprianou_Ch06_Bridges_withTopCoeAddV2
-- name    : Kyprianou.Ch06.Bridges.withTopCoeAddV2
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-01T01:55:49.723936+00:00
-- url     : https://prove2.me/theorems/100189c6-2648-51a9-94c4-bd49ae61e8f3
-- title:
--   NNReal addition commutes with WithTop coercion
-- statement:
--   Coercing a sum equals the sum of coercions; used to move between NNReal and WithTop lifetime comparisons.
-- source:
--   Supports lifetime arithmetic for Theorem 6.15.

import Definitions.hex_6b.hex_3b.Def_Kyprianou_Ch06_CanonicalExcursionMarksAndConfigurationV2
open MeasureTheory Filter
open scoped NNReal ENNReal
set_option autoImplicit false

open Kyprianou.Ch06

theorem Kyprianou.Ch06.Bridges.withTopCoeAddV2
    (s t : NNReal) :
    ((s + t : NNReal) : WithTop NNReal) = (s : WithTop NNReal) + (t : WithTop NNReal) := by sorry
