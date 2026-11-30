-- Prove2me | Theorems.hex_41.hex_aa.Thm_Scott1980_Neighborhood_leastStep_mem
-- name    : Scott1980.Neighborhood.leastStep_mem
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T10:49:40.946455+00:00
-- url     : https://prove2.me/theorems/41aafdc3-8192-5512-83f0-b3195986bf50
-- title:
--   Neighborhood: least Step mem
-- statement:
--   The Neighborhood construction uses the least Step mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise321.lean#L75-L81
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise321.lean#L75-L81

import Definitions.hex_33.hex_ce.Def_Scott1980_Neighborhood_FunctionSpace
import Definitions.hex_69.hex_d1.Def_Scott1980_Neighborhood_Exercise321
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem ApproximableMap
variable {α β : Type*} {V₀ : NeighborhoodSystem α} {V₁ : NeighborhoodSystem β}

theorem Scott1980.Neighborhood.leastStep_mem {Y : Set α} {Z : Set β} (hY : V₀.mem Y) (hZ : V₁.mem Z) :
    leastStep Y Z hY hZ ∈ step Y Z := by sorry
