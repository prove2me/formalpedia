-- Prove2me | Theorems.hex_3f.hex_af.Thm_Scott1980_Neighborhood_ApproximableMap_fixAbove_least
-- name    : Scott1980.Neighborhood.ApproximableMap.fixAbove_least
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T11:47:46.615568+00:00
-- url     : https://prove2.me/theorems/3fafdcaa-c3c3-4901-81df-e92731896f3d
-- title:
--   Approximable Map: fix Above least
-- statement:
--   **Exercise 4.7 (Scott 1981, PRG-19).** `fixAbove f ha` is the *least* fixed point above `a`:
--   any `z` with `a ⊑ z` and `f(z) ⊑ z` lies above it. (Relativized form of 4.2(iii).)
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise407.lean#L103-L111
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise407.lean#L103-L111

import Definitions.hex_b8.hex_6a.Def_Scott1980_Neighborhood_Theorem41
import Definitions.hex_5f.hex_c5.Def_Scott1980_Neighborhood_ApproximableExercises
import Definitions.hex_23.hex_e1.Def_Scott1980_Neighborhood_Exercise407
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem ApproximableMap
variable {α : Type*} {V : NeighborhoodSystem α}
open Scott1980.Neighborhood.ApproximableMap

theorem Scott1980.Neighborhood.ApproximableMap.fixAbove_least (f : ApproximableMap V V) {a : V.Element} (ha : a ≤ f.toElementMap a)
    {z : V.Element} (haz : a ≤ z) (hz : f.toElementMap z ≤ z) : f.fixAbove ha ≤ z := by sorry
