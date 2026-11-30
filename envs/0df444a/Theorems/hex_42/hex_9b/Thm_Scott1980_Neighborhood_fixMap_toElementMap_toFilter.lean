-- Prove2me | Theorems.hex_42.hex_9b.Thm_Scott1980_Neighborhood_fixMap_toElementMap_toFilter
-- name    : Scott1980.Neighborhood.fixMap_toElementMap_toFilter
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T15:47:18.514658+00:00
-- url     : https://prove2.me/theorems/429bd8a5-9b0a-59b7-bb5d-bd6c2f5d3613
-- title:
--   Neighborhood: fix Map to Element Map to Filter
-- statement:
--   `fix` applied to (the filter of) an approximable map `f` returns the least fixed point of `f`.
--   This is the bridge to the "for any `f : 𝒟 → 𝒟`" form of Theorem 4.2, using the Theorem 3.10
--   isomorphism `toApproxMap (toFilter f) = f`.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Theorem41.lean#L329-L335
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Theorem41.lean#L329-L335

import Definitions.hex_33.hex_ce.Def_Scott1980_Neighborhood_FunctionSpace
import Definitions.hex_5f.hex_c5.Def_Scott1980_Neighborhood_ApproximableExercises
import Definitions.hex_b8.hex_6a.Def_Scott1980_Neighborhood_Theorem41
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem ApproximableMap
variable {α : Type*} {V : NeighborhoodSystem α}
open ApproximableMap

theorem Scott1980.Neighborhood.fixMap_toElementMap_toFilter (V : NeighborhoodSystem α) (f : ApproximableMap V V) :
    (fixMap V).toElementMap (toFilter f) = f.fixElement := by sorry
