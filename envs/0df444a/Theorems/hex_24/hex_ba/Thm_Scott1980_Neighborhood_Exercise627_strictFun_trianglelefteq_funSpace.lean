-- Prove2me | Theorems.hex_24.hex_ba.Thm_Scott1980_Neighborhood_Exercise627_strictFun_trianglelefteq_funSpace
-- name    : Scott1980.Neighborhood.Exercise627.strictFun_trianglelefteq_funSpace
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T18:34:38.338135+00:00
-- url     : https://prove2.me/theorems/24ba280f-5d7d-5585-9f46-79c0ff75317c
-- title:
--   Exercise627: strict Fun trianglelefteq fun Space
-- statement:
--   **Exercise 6.27 (5).** `(𝒟 →⊥ ℰ) ⊴ (𝒟 → ℰ)` for all `𝒟, ℰ` (choice-free).
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise627.lean#L511-L513
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise627.lean#L511-L513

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
variable {h₀ : ∀ X, D₀.mem X → X.Nonempty} {h₁ : ∀ Y, D₁.mem Y → Y.Nonempty}
variable {α β : Type*} {V₀ : NeighborhoodSystem α} {V₁ : NeighborhoodSystem β}

theorem Scott1980.Neighborhood.Exercise627.strictFun_trianglelefteq_funSpace (V₀ : NeighborhoodSystem α) (V₁ : NeighborhoodSystem β) :
    strictFun V₀ V₁ ⊴ funSpace V₀ V₁ := by sorry
