-- Prove2me | Theorems.hex_47.hex_8e.Thm_Scott1980_Neighborhood_toApproxMap_constFunMap
-- name    : Scott1980.Neighborhood.toApproxMap_constFunMap
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T22:31:46.535213+00:00
-- url     : https://prove2.me/theorems/478ebc89-a1ff-5a69-ac96-a86bf8b08d51
-- title:
--   Neighborhood: to Approx Map const Fun Map
-- statement:
--   The Neighborhood construction uses the to Approx Map const Fun Map property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise820.lean#L161-L163
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise820.lean#L161-L163

import Definitions.hex_db.hex_fe.Def_Scott1980_Neighborhood_Exercise817
import Definitions.hex_33.hex_ce.Def_Scott1980_Neighborhood_FunctionSpace
import Definitions.hex_6f.hex_07.Def_Scott1980_Neighborhood_Exercise820
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem ApproximableMap
universe u v
variable {α : Type u} {β : Type v} (A : NeighborhoodSystem α) (B : NeighborhoodSystem β)

theorem Scott1980.Neighborhood.toApproxMap_constFunMap (b : B.Element) (a : A.Element) :
    (toApproxMap ((constFunMap A B).toElementMap b)).toElementMap a = b := by sorry
