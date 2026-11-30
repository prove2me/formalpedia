-- Prove2me | Theorems.hex_42.hex_b2.Thm_Scott1980_Neighborhood_Exercise627_otimesTok_subsystem_prodTok
-- name    : Scott1980.Neighborhood.Exercise627.otimesTok_subsystem_prodTok
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T18:25:12.515171+00:00
-- url     : https://prove2.me/theorems/42b2eee2-c22f-599e-99e9-050d443a2824
-- title:
--   Exercise627: otimes Tok subsystem prod Tok
-- statement:
--   The Exercise627 construction uses the otimes Tok subsystem prod Tok property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise627.lean#L59-L81
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise627.lean#L59-L81

import Definitions.hex_fd.hex_e3.Def_Scott1980_Neighborhood_Exercise621
import Definitions.hex_9a.hex_3a.Def_Scott1980_Neighborhood_Lemma615
import Definitions.hex_1c.hex_af.Def_Scott1980_Neighborhood_Exercise627
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem ApproximableMap Scott1980.Neighborhood.Exercise619
open Scott1980.Neighborhood.Example62 Scott1980.Neighborhood.ExampleB
open Scott1980.Neighborhood.Exercise510
open Scott1980.Neighborhood.Exercise627
variable {D₀ D₁ : NeighborhoodSystem Str}

theorem Scott1980.Neighborhood.Exercise627.otimesTok_subsystem_prodTok (D₀ D₁ : NeighborhoodSystem Str) :
    otimesTok D₀ D₁ ◁ prodTok D₀ D₁ := by sorry
