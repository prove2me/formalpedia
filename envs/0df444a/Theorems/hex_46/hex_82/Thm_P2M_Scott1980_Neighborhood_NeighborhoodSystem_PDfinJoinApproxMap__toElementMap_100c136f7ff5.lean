-- Prove2me | Theorems.hex_46.hex_82.Thm_P2M_Scott1980_Neighborhood_NeighborhoodSystem_PDfinJoinApproxMap__toElementMap_100c136f7ff5
-- name    : P2M_Scott1980_Neighborhood_NeighborhoodSystem_PDfinJoinApproxMap__toElementMap_100c136f7ff5
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T20:47:18.16672+00:00
-- url     : https://prove2.me/theorems/46821c8c-f4ed-5870-823e-3e4d6bd37867
-- title:
--   P2 M Scott1980 Neighborhood Neighborhood System PDfin Join Approx Map  to Element Map 100c136f7ff5: P2 M Scott1980 Neighborhood Neighborhood System PDfin Join Approx Map  to Element Map 100c136f7ff5
-- statement:
--   **Proposition 7.12 — binary join action.** `PDfinJoinApproxMap₂(x, y) = {x, y}`.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Proposition712.lean#L214-L232
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Proposition712.lean#L214-L232

import Definitions.hex_c2.hex_16.Def_Scott1980_Neighborhood_Definition711
import Definitions.hex_47.hex_68.Def_Scott1980_Neighborhood_Definition72
import Definitions.hex_5f.hex_c5.Def_Scott1980_Neighborhood_ApproximableExercises
import Definitions.hex_38.hex_8d.Def_Scott1980_Neighborhood_Product
import Definitions.hex_d8.hex_05.Def_Scott1980_Neighborhood_Proposition710
import Definitions.hex_f7.hex_08.Def_Scott1980_Neighborhood_Theorem74
import Definitions.hex_9a.hex_3a.Def_Scott1980_Neighborhood_Lemma615
import Mathlib.Tactic
import Definitions.hex_44.hex_6d.Def_Scott1980_Neighborhood_Proposition712
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem ApproximableMap ApproximableMap₂ Domain.Recursive
open Scott1980.Neighborhood.NeighborhoodSystem
variable {α : Type*} (V : NeighborhoodSystem α)

theorem P2M_Scott1980_Neighborhood_NeighborhoodSystem_PDfinJoinApproxMap__toElementMap_100c136f7ff5 (x y : V.Element) :
    (PDfinJoinApproxMap₂ (V := V)).toElementMap₂ x y = V.PDfinJoin 2 ![x, y] := by sorry

alias «Scott1980».«Neighborhood».«NeighborhoodSystem».«PDfinJoinApproxMap₂_toElementMap» := P2M_Scott1980_Neighborhood_NeighborhoodSystem_PDfinJoinApproxMap__toElementMap_100c136f7ff5
