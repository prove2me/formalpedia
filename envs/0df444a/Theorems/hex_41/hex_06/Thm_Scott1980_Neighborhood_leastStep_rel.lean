-- Prove2me | Theorems.hex_41.hex_06.Thm_Scott1980_Neighborhood_leastStep_rel
-- name    : Scott1980.Neighborhood.leastStep_rel
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T11:38:19.646421+00:00
-- url     : https://prove2.me/theorems/4106c861-8541-41f5-9210-a228be606773
-- title:
--   Neighborhood: least Step rel
-- statement:
--   `f₀ = leastStep Y Z` relates `Y'` to `Z'` iff (`Y' ⊆ Y` and `Z ⊆ Z'`) or `Z' = Δ₂`.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise321.lean#L89-L93
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise321.lean#L89-L93

import Definitions.hex_33.hex_ce.Def_Scott1980_Neighborhood_FunctionSpace
import Definitions.hex_69.hex_d1.Def_Scott1980_Neighborhood_Exercise321
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem ApproximableMap
variable {α β : Type*} {V₀ : NeighborhoodSystem α} {V₁ : NeighborhoodSystem β}

theorem Scott1980.Neighborhood.leastStep_rel {Y : Set α} {Z : Set β} (hY : V₀.mem Y) (hZ : V₁.mem Z)
    {Y' : Set α} {Z' : Set β} (hY' : V₀.mem Y') (hZ' : V₁.mem Z') :
    (leastStep Y Z hY hZ).rel Y' Z' ↔ interYs V₁.master [(Y, Z)] Y' ⊆ Z' := by sorry
