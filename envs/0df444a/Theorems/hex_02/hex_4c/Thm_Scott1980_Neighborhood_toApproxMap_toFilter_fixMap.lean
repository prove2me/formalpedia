-- Prove2me | Theorems.hex_02.hex_4c.Thm_Scott1980_Neighborhood_toApproxMap_toFilter_fixMap
-- name    : Scott1980.Neighborhood.toApproxMap_toFilter_fixMap
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T10:56:30.708552+00:00
-- url     : https://prove2.me/theorems/024c68b9-4fa4-59d8-99e6-5f6e99350f34
-- title:
--   Neighborhood: to Approx Map to Filter fix Map
-- statement:
--   `fix`, as the element of `E = ((𝒟 → 𝒟) → 𝒟)` corresponding to the operator `fixMap`, unfolds
--   under `toApproxMap` back to `fixMap` (the `funSpace` round-trip).
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise409.lean#L62-L65
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise409.lean#L62-L65

import Definitions.hex_b8.hex_6a.Def_Scott1980_Neighborhood_Theorem41
import Definitions.hex_4c.hex_fa.Def_Scott1980_Neighborhood_Exercise409
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem ApproximableMap
variable {α : Type*}

theorem Scott1980.Neighborhood.toApproxMap_toFilter_fixMap (V : NeighborhoodSystem α) :
    toApproxMap (toFilter (fixMap V)) = fixMap V := by sorry
