-- Prove2me | Theorems.hex_03.hex_4c.Thm_Scott1980_Neighborhood_Exercise724_cone_subset_cone_iff_nbhd_embStr
-- name    : Scott1980.Neighborhood.Exercise724.cone_subset_cone_iff_nbhd_embStr
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T21:36:49.873457+00:00
-- url     : https://prove2.me/theorems/034c2f3a-ba3c-4b79-97df-66ad8e0c3777
-- title:
--   Exercise724: cone subset cone iff nbhd emb Str
-- statement:
--   **The connection between `B` and `L` (Exercise 7.24, third claim), at the neighbourhood
--   level.** `B`'s cone-inclusion order embeds into `L`'s nbhd-inclusion order via `embStr`: `σ`'s cone
--   sits inside `τ`'s cone in `B` iff `embStr σ`'s neighbourhood sits inside `embStr τ`'s in `L`.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise724.lean#L867-L869
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise724.lean#L867-L869

import Definitions.hex_49.hex_e4.Def_Scott1980_Neighborhood_Definition71
import Definitions.hex_cb.hex_90.Def_Scott1980_Neighborhood_ExampleB
import Definitions.hex_bb.hex_2d.Def_Scott1980_Neighborhood_Example23
import Definitions.hex_33.hex_a7.Def_Scott1980_Neighborhood_Theorem75
import Definitions.hex_17.hex_06.Def_Scott1980_Neighborhood_Exercise724
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood Scott1980.Neighborhood.Exercise724
open NeighborhoodSystem Domain.Recursive

theorem Scott1980.Neighborhood.Exercise724.cone_subset_cone_iff_nbhd_embStr (σ τ : ExampleB.Str) :
    ExampleB.cone σ ⊆ ExampleB.cone τ ↔ nbhd (embStr σ) ⊆ nbhd (embStr τ) := by sorry
