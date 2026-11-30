-- Prove2me | Theorems.hex_16.hex_f6.Thm_Scott1980_Neighborhood_trianglelefteq_iterSys
-- name    : Scott1980.Neighborhood.trianglelefteq_iterSys
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T18:11:37.766126+00:00
-- url     : https://prove2.me/theorems/16f6bff4-ea3b-581e-afe3-a04b65e0482a
-- title:
--   Neighborhood: trianglelefteq iter Sys
-- statement:
--   **Exercise 8.25 (Scott 1981, PRG-19): `𝒟 ⊴ 𝒟^∞`**, for every `𝒟`. Specialized to `𝒟 = 𝒰` this is
--   Scott's remark `𝒰 ⊴ 𝒰^∞`.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise825Embed.lean#L73-L75
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise825Embed.lean#L73-L75

import Definitions.hex_c6.hex_18.Def_Scott1980_Neighborhood_Exercise511
import Definitions.hex_2f.hex_4d.Def_Scott1980_Neighborhood_Exercise618
import Definitions.hex_9a.hex_3a.Def_Scott1980_Neighborhood_Lemma615
import Definitions.hex_5b.hex_bb.Def_Scott1980_Neighborhood_Exercise825Embed
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem ApproximableMap Scott1980.Neighborhood.Exercise511
variable {α : Type*} (V : NeighborhoodSystem α)

theorem Scott1980.Neighborhood.trianglelefteq_iterSys : V ⊴ iterSys V := by sorry
