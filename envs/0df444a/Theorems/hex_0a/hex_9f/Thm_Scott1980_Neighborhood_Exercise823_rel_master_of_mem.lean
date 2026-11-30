-- Prove2me | Theorems.hex_0a.hex_9f.Thm_Scott1980_Neighborhood_Exercise823_rel_master_of_mem
-- name    : Scott1980.Neighborhood.Exercise823.rel_master_of_mem
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T22:06:53.11118+00:00
-- url     : https://prove2.me/theorems/0a9ffc29-2195-5973-949e-283955cfc959
-- title:
--   Exercise823: rel master of mem
-- statement:
--   Every approximable map relates every consistent neighbourhood to the master (widen the master
--   relation's input down to `X` using `mono`, since `X ⊆ Δ` always).
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise823.lean#L116-L118
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise823.lean#L116-L118

import Definitions.hex_30.hex_7d.Def_Scott1980_Neighborhood_Theorem86
import Definitions.hex_b8.hex_6a.Def_Scott1980_Neighborhood_Theorem41
import Definitions.hex_30.hex_44.Def_Scott1980_Neighborhood_Exercise315
import Definitions.hex_51.hex_9e.Def_Scott1980_Neighborhood_Exercise816
import Definitions.hex_64.hex_c5.Def_Scott1980_Neighborhood_Exercise823
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem ApproximableMap Sub8_6
open Scott1980.Neighborhood.Exercise823
variable {α : Type} {E : NeighborhoodSystem α}

theorem Scott1980.Neighborhood.Exercise823.rel_master_of_mem (f : ApproximableMap E E) {X : Set α} (hX : E.mem X) :
    f.rel X E.master := by sorry
