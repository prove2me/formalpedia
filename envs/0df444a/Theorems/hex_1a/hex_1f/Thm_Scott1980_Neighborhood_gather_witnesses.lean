-- Prove2me | Theorems.hex_1a.hex_1f.Thm_Scott1980_Neighborhood_gather_witnesses
-- name    : Scott1980.Neighborhood.gather_witnesses
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T20:43:16.51404+00:00
-- url     : https://prove2.me/theorems/1a1f170f-3cb2-5275-b15c-e745b4f3476f
-- title:
--   Neighborhood: gather witnesses
-- statement:
--   **Choice-free witness gathering (single list).** From `∀ X ∈ L₁, ∃ Y ∈ L₂, f.rel X Y`, build one
--   list `M` of `(X, Y)` pairs, each drawn from `L₁ × L₂` and `f`-related, that *covers* `L₁`: every
--   `X ∈ L₁` has a matching `Y` with `(X, Y) ∈ M`. (The one-map analogue of `comp_witness`.)
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise719.lean#L340-L361
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise719.lean#L340-L361

import Definitions.hex_d8.hex_05.Def_Scott1980_Neighborhood_Proposition710
import Definitions.hex_47.hex_68.Def_Scott1980_Neighborhood_Definition72
import Definitions.hex_33.hex_ce.Def_Scott1980_Neighborhood_FunctionSpace
import Definitions.hex_8e.hex_2f.Def_Scott1980_Neighborhood_Exercise719
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem Domain.Recursive ApproximableMap
variable {α β γ : Type*}
variable {V : NeighborhoodSystem α} {W : NeighborhoodSystem β} {U : NeighborhoodSystem γ}

theorem Scott1980.Neighborhood.gather_witnesses (f : ApproximableMap V W) :
    ∀ (L₁ : List (Set α)) (L₂ : List (Set β)), (∀ X ∈ L₁, ∃ Y ∈ L₂, f.rel X Y) →
      ∃ M : List (Set α × Set β), (∀ p ∈ M, p.1 ∈ L₁ ∧ p.2 ∈ L₂ ∧ f.rel p.1 p.2) ∧
        ∀ X ∈ L₁, ∃ Y ∈ L₂, (X, Y) ∈ M := by sorry
