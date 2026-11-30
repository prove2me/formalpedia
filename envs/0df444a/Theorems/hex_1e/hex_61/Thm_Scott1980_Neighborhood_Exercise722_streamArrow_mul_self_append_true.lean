-- Prove2me | Theorems.hex_1e.hex_61.Thm_Scott1980_Neighborhood_Exercise722_streamArrow_mul_self_append_true
-- name    : Scott1980.Neighborhood.Exercise722.streamArrow_mul_self_append_true
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T18:36:07.658932+00:00
-- url     : https://prove2.me/theorems/1e61655b-4a09-5731-9182-e1ec8ae8a835
-- title:
--   Exercise722: stream Arrow mul self append true
-- statement:
--   **Scott's third equation.** `σ1⃗ · σ1⃗ = σ1⃗`, where `σ1⃗ := streamArrow (σ ++ [true])` is the
--   arrow of the *combined* token `σ1` (Scott's notation `σ⃗1⃗` names the infinite repetition of the
--   word `σ` followed by `1`, not a product of two separate arrows — matching how the file's earlier
--   `streamElem`-based examples read the same equation). An instance of `streamArrow_mul_self`.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise722.lean#L408-L411
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise722.lean#L408-L411

import Definitions.hex_55.hex_74.Def_Scott1980_Neighborhood_Basic
import Definitions.hex_b8.hex_6a.Def_Scott1980_Neighborhood_Theorem41
import Mathlib.Data.Set.Insert
import Definitions.hex_b3.hex_ca.Def_Scott1980_Neighborhood_Exercise722
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open Scott1980.Neighborhood.Exercise722
open NeighborhoodSystem ApproximableMap

theorem Scott1980.Neighborhood.Exercise722.streamArrow_mul_self_append_true (σ : List Bool) :
    mulElem (streamArrow (σ ++ [true])) (streamArrow (σ ++ [true])) =
      streamArrow (σ ++ [true]) := by sorry
