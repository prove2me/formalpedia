-- Prove2me | Theorems.hex_2d.hex_a0.Thm_Scott1980_Neighborhood_Example23_parityMap_rel_cone
-- name    : Scott1980.Neighborhood.Example23.parityMap_rel_cone
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T06:36:39.275417+00:00
-- url     : https://prove2.me/theorems/2da0b389-284c-5f27-bc7f-b1bb50194a2d
-- title:
--   Example23: parity Map rel cone
-- statement:
--   **`parityMap`'s relation on a cone, read off.** `cone σ f Y ↔ Y ∈ valElt(scan σ)` — the
--   defining existential collapses since a cone has a *unique* generating prefix (`cone_injective`).
--   (Used throughout Exercise 2.16's uniqueness argument.)
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Example23.lean#L164-L171
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Example23.lean#L164-L171

import Definitions.hex_10.hex_e1.Def_Scott1980_Neighborhood_Approximable
import Definitions.hex_ee.hex_59.Def_Scott1980_Neighborhood_Example12
import Definitions.hex_cb.hex_90.Def_Scott1980_Neighborhood_ExampleB
import Definitions.hex_bb.hex_2d.Def_Scott1980_Neighborhood_Example23
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood Scott1980.Neighborhood.Example23
open Scott1980.Neighborhood NeighborhoodSystem ExampleB

theorem Scott1980.Neighborhood.Example23.parityMap_rel_cone (σ : Str) (Y : Set Example12.Token) :
    parityMap.rel (cone σ) Y ↔ (valElt (scan σ)).mem Y := by sorry
