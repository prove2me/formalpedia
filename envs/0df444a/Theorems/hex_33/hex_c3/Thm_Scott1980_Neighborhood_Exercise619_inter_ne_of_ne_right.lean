-- Prove2me | Theorems.hex_33.hex_c3.Thm_Scott1980_Neighborhood_Exercise619_inter_ne_of_ne_right
-- name    : Scott1980.Neighborhood.Exercise619.inter_ne_of_ne_right
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T18:26:47.374733+00:00
-- url     : https://prove2.me/theorems/33c30522-d89e-5c61-8e4f-9756528a4825
-- title:
--   Exercise619: inter ne of ne right
-- statement:
--   The Exercise619 construction uses the inter ne of ne right property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise621.lean#L54-L56
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise621.lean#L54-L56

import Definitions.hex_83.hex_a3.Def_Scott1980_Neighborhood_Exercise619PartB
import Definitions.hex_fd.hex_e3.Def_Scott1980_Neighborhood_Exercise621
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem ApproximableMap Scott1980.Neighborhood.Exercise619
open Scott1980.Neighborhood.Example62 Scott1980.Neighborhood.ExampleB
open Scott1980.Neighborhood.Exercise510
open Scott1980.Neighborhood.Exercise619
variable {D₀ D₁ : NeighborhoodSystem Str}

theorem Scott1980.Neighborhood.Exercise619.inter_ne_of_ne_right {X X' Δ : Set Str} (hX' : X' ⊆ Δ) (hne : X' ≠ Δ) : X ∩ X' ≠ Δ := by sorry
