-- Prove2me | Theorems.hex_06.hex_0f.Thm_Scott1980_Neighborhood_ApproximableMap_fixElement_below_unique
-- name    : Scott1980.Neighborhood.ApproximableMap.fixElement_below_unique
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T11:53:26.541947+00:00
-- url     : https://prove2.me/theorems/060f8263-8e88-5e4b-b706-7f0e8b73fbc0
-- title:
--   Approximable Map: fix Element below unique
-- statement:
--   **Exercise 4.10 (Scott 1981, PRG-19).** Any fixed point of `f` below `fix(f)` *is* `fix(f)`:
--   a fixed point is a pre-fixed point, so leastness forces `fix(f) ⊑ x`.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise410.lean#L189-L192
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise410.lean#L189-L192

import Definitions.hex_b8.hex_6a.Def_Scott1980_Neighborhood_Theorem41
import Definitions.hex_a6.hex_d2.Def_Scott1980_Neighborhood_Exercise410
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem ApproximableMap
variable {α : Type*} {V : NeighborhoodSystem α}
open Scott1980.Neighborhood.ApproximableMap

theorem Scott1980.Neighborhood.ApproximableMap.fixElement_below_unique (f : ApproximableMap V V) {x : V.Element}
    (hxle : x ≤ f.fixElement) (hxfix : f.toElementMap x = x) : x = f.fixElement := by sorry
