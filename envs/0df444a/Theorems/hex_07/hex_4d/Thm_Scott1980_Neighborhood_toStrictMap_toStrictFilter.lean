-- Prove2me | Theorems.hex_07.hex_4d.Thm_Scott1980_Neighborhood_toStrictMap_toStrictFilter
-- name    : Scott1980.Neighborhood.toStrictMap_toStrictFilter
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T09:43:58.484158+00:00
-- url     : https://prove2.me/theorems/074d28df-3d78-5c90-bcb9-271261101136
-- title:
--   Neighborhood: to Strict Map to Strict Filter
-- statement:
--   `toStrictMap ∘ toStrictFilter = id` (the right inverse of the strict-function-space
--   representation, Exercise 5.10).
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Definition68.lean#L104-L107
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Definition68.lean#L104-L107

import Definitions.hex_5c.hex_68.Def_Scott1980_Neighborhood_Definition63
import Definitions.hex_76.hex_4f.Def_Scott1980_Neighborhood_Exercise510
import Definitions.hex_38.hex_aa.Def_Scott1980_Neighborhood_Definition68
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem ApproximableMap Scott1980.Neighborhood.Exercise510
universe u

theorem Scott1980.Neighborhood.toStrictMap_toStrictFilter {α β : Type*} {V₀ : NeighborhoodSystem α}
    {V₁ : NeighborhoodSystem β} (f : StrictMap V₀ V₁) :
    toStrictMap (toStrictFilter f) = f := by sorry
