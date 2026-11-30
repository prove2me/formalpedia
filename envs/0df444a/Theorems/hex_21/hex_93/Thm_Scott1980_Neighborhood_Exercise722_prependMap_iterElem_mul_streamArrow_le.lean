-- Prove2me | Theorems.hex_21.hex_93.Thm_Scott1980_Neighborhood_Exercise722_prependMap_iterElem_mul_streamArrow_le
-- name    : Scott1980.Neighborhood.Exercise722.prependMap_iterElem_mul_streamArrow_le
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T13:47:06.979386+00:00
-- url     : https://prove2.me/theorems/219349f4-054d-522c-893c-87a28b5427ea
-- title:
--   Exercise722: prepend Map iter Elem mul stream Arrow le
-- statement:
--   **Per-approximant bound**: `fⁿ(⊥) · σ⃗ ≤ σ⃗`, by induction using `mulElem_bot_le` (base case)
--   and associativity + monotonicity + `streamArrow_eq` (step).
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise722.lean#L364-L382
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise722.lean#L364-L382

import Definitions.hex_55.hex_74.Def_Scott1980_Neighborhood_Basic
import Definitions.hex_b8.hex_6a.Def_Scott1980_Neighborhood_Theorem41
import Mathlib.Data.Set.Insert
import Definitions.hex_b3.hex_ca.Def_Scott1980_Neighborhood_Exercise722
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open Scott1980.Neighborhood.Exercise722
open NeighborhoodSystem ApproximableMap

theorem Scott1980.Neighborhood.Exercise722.prependMap_iterElem_mul_streamArrow_le (σ : List Bool) :
    ∀ n, mulElem ((prependMap σ).iterElem n) (streamArrow σ) ≤ streamArrow σ
  := by sorry
