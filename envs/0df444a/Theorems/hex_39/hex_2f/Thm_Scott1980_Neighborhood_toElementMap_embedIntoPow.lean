-- Prove2me | Theorems.hex_39.hex_2f.Thm_Scott1980_Neighborhood_toElementMap_embedIntoPow
-- name    : Scott1980.Neighborhood.toElementMap_embedIntoPow
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T18:09:50.770951+00:00
-- url     : https://prove2.me/theorems/392f2811-1a2d-5600-b894-2b9a2fb5f4e9
-- title:
--   Neighborhood: to Element Map embed Into Pow
-- statement:
--   The Neighborhood construction uses the to Element Map embed Into Pow property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise825Embed.lean#L39-L42
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise825Embed.lean#L39-L42

import Definitions.hex_c6.hex_18.Def_Scott1980_Neighborhood_Exercise511
import Definitions.hex_2f.hex_4d.Def_Scott1980_Neighborhood_Exercise618
import Definitions.hex_9a.hex_3a.Def_Scott1980_Neighborhood_Lemma615
import Definitions.hex_5b.hex_bb.Def_Scott1980_Neighborhood_Exercise825Embed
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem ApproximableMap Scott1980.Neighborhood.Exercise511
variable {α : Type*} (V : NeighborhoodSystem α)

theorem Scott1980.Neighborhood.toElementMap_embedIntoPow (x : V.Element) :
    (embedIntoPow V).toElementMap x = (push V).toElementMap (pair x (iterSys V).bot) := by sorry
