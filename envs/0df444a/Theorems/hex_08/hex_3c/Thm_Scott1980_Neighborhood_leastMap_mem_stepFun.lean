-- Prove2me | Theorems.hex_08.hex_3c.Thm_Scott1980_Neighborhood_leastMap_mem_stepFun
-- name    : Scott1980.Neighborhood.leastMap_mem_stepFun
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T09:45:38.690512+00:00
-- url     : https://prove2.me/theorems/083cc6c0-96ef-5f70-8e86-3e658a49a571
-- title:
--   Neighborhood: least Map mem step Fun
-- statement:
--   **Proposition 3.9 (Scott 1981, PRG-19).** The least map `f₀` belongs to the neighbourhood:
--   `Xᵢ f₀ Yᵢ` for every `(Xᵢ, Yᵢ) ∈ L`.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/FunctionSpace.lean#L376-L379
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/FunctionSpace.lean#L376-L379

import Definitions.hex_38.hex_8d.Def_Scott1980_Neighborhood_Product
import Definitions.hex_00.hex_03.Def_Scott1980_Neighborhood_Exercise127
import Definitions.hex_33.hex_ce.Def_Scott1980_Neighborhood_FunctionSpace
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem ApproximableMap
variable {α β γ : Type*} {V₀ : NeighborhoodSystem α} {V₁ : NeighborhoodSystem β}

theorem Scott1980.Neighborhood.leastMap_mem_stepFun {L : List (Set α × Set β)} (hL : ∀ p ∈ L, V₀.mem p.1 ∧ V₁.mem p.2)
    (hcons : ∀ {X}, V₀.mem X → V₁.mem (interYs V₁.master L X)) : leastMap L hL hcons ∈ stepFun L := by sorry
