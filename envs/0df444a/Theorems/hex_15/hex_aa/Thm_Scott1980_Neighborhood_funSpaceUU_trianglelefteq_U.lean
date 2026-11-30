-- Prove2me | Theorems.hex_15.hex_aa.Thm_Scott1980_Neighborhood_funSpaceUU_trianglelefteq_U
-- name    : Scott1980.Neighborhood.funSpaceUU_trianglelefteq_U
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T22:47:17.040382+00:00
-- url     : https://prove2.me/theorems/15aa70a9-5d9a-411e-b560-fb67aa7821b9
-- title:
--   Neighborhood: fun Space UU trianglelefteq U
-- statement:
--   **Exercise 8.17, Part 1 (`→`).** `iArrow/jArrow` already are the pair `𝒰→𝒰 ⇄ 𝒰`; bonus `⊴`.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise817.lean#L169-L170
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise817.lean#L169-L170

import Definitions.hex_9f.hex_6d.Def_Scott1980_Neighborhood_Theorem88a
import Definitions.hex_9a.hex_3a.Def_Scott1980_Neighborhood_Lemma615
import Definitions.hex_82.hex_d6.Def_Scott1980_Neighborhood_Proposition612
import Definitions.hex_34.hex_44.Def_Scott1980_Neighborhood_Theorem69
import Definitions.hex_0e.hex_dc.Def_Scott1980_Neighborhood_Definition89
import Definitions.hex_24.hex_ef.Def_Scott1980_Neighborhood_Exercise812g4
import Definitions.hex_db.hex_fe.Def_Scott1980_Neighborhood_Exercise817
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem ApproximableMap Subsystem
universe u v w
variable {α : Type u} {β : Type v} {γ : Type w}

theorem Scott1980.Neighborhood.funSpaceUU_trianglelefteq_U : funSpace U U ⊴ U := by sorry
