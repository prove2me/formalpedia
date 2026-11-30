-- Prove2me | Theorems.hex_18.hex_88.Thm_Scott1980_Neighborhood_leastStep_eq_of_step_eq
-- name    : Scott1980.Neighborhood.leastStep_eq_of_step_eq
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T11:40:22.069258+00:00
-- url     : https://prove2.me/theorems/18883eb0-c941-411d-8a41-5012522c2063
-- title:
--   Neighborhood: least Step eq of step eq
-- statement:
--   The least elements of equal step neighbourhoods coincide.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise321.lean#L120-L126
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise321.lean#L120-L126

import Definitions.hex_33.hex_ce.Def_Scott1980_Neighborhood_FunctionSpace
import Definitions.hex_69.hex_d1.Def_Scott1980_Neighborhood_Exercise321
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem ApproximableMap
variable {α β : Type*} {V₀ : NeighborhoodSystem α} {V₁ : NeighborhoodSystem β}

theorem Scott1980.Neighborhood.leastStep_eq_of_step_eq {Y : Set α} {Z : Set β} (hY : V₀.mem Y) (hZ : V₁.mem Z)
    {Y' : Set α} {Z' : Set β} (hY' : V₀.mem Y') (hZ' : V₁.mem Z')
    (h : (step Y Z : Set (ApproximableMap V₀ V₁)) = step Y' Z') :
    leastStep Y Z hY hZ = leastStep Y' Z' hY' hZ' := by sorry
