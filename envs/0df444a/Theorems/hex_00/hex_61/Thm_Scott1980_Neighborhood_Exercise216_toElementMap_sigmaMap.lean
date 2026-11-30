-- Prove2me | Theorems.hex_00.hex_61.Thm_Scott1980_Neighborhood_Exercise216_toElementMap_sigmaMap
-- name    : Scott1980.Neighborhood.Exercise216.toElementMap_sigmaMap
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T14:13:06.875299+00:00
-- url     : https://prove2.me/theorems/00615407-fd0b-5c4c-8a48-0dbda44dcec8
-- title:
--   Exercise216: to Element Map sigma Map
-- statement:
--   **Exercise 2.16.** The elementwise action of `sigmaMap σ` is Scott's `σx`: `(sigmaMap σ)(x) =
--   σx` for every `x ∈ |B|`.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise216.lean#L61-L69
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise216.lean#L61-L69

import Definitions.hex_10.hex_e1.Def_Scott1980_Neighborhood_Approximable
import Definitions.hex_cb.hex_90.Def_Scott1980_Neighborhood_ExampleB
import Definitions.hex_bb.hex_2d.Def_Scott1980_Neighborhood_Example23
import Definitions.hex_02.hex_57.Def_Scott1980_Neighborhood_Exercise216
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood Scott1980.Neighborhood.Exercise216
open Scott1980.Neighborhood NeighborhoodSystem ExampleB

theorem Scott1980.Neighborhood.Exercise216.toElementMap_sigmaMap (σ : Str) (x : B.Element) :
    (sigmaMap σ).toElementMap x = sigmaElt σ x := by sorry
