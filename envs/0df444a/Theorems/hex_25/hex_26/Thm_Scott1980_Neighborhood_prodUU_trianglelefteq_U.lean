-- Prove2me | Theorems.hex_25.hex_26.Thm_Scott1980_Neighborhood_prodUU_trianglelefteq_U
-- name    : Scott1980.Neighborhood.prodUU_trianglelefteq_U
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T22:44:29.528142+00:00
-- url     : https://prove2.me/theorems/25266960-996f-5592-ab0d-661b7499696c
-- title:
--   Neighborhood: prod UU trianglelefteq U
-- statement:
--   **Exercise 8.17, Part 1 (`×`).** `iTimes/jTimes` already are the pair `𝒰×𝒰 ⇄ 𝒰`; bonus `⊴`.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise817.lean#L165-L166
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise817.lean#L165-L166

import Definitions.hex_9f.hex_6d.Def_Scott1980_Neighborhood_Theorem88a
import Definitions.hex_9a.hex_3a.Def_Scott1980_Neighborhood_Lemma615
import Definitions.hex_82.hex_d6.Def_Scott1980_Neighborhood_Proposition612
import Definitions.hex_34.hex_44.Def_Scott1980_Neighborhood_Theorem69
import Definitions.hex_0e.hex_dc.Def_Scott1980_Neighborhood_Definition89
import Definitions.hex_24.hex_ef.Def_Scott1980_Neighborhood_Exercise812g4
import Definitions.hex_db.hex_fe.Def_Scott1980_Neighborhood_Exercise817
import Theorems.hex_40.hex_3d.Thm_Scott1980_Neighborhood_Isomorphic_prod

set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem ApproximableMap Subsystem
universe u v w
variable {α : Type u} {β : Type v} {γ : Type w}

theorem Scott1980.Neighborhood.prodUU_trianglelefteq_U : prod U U ⊴ U := by sorry
