-- Prove2me | Theorems.hex_40.hex_ff.Thm_Scott1980_Neighborhood_Exercise627_otimes_trianglelefteq_prod
-- name    : Scott1980.Neighborhood.Exercise627.otimes_trianglelefteq_prod
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T18:32:42.276967+00:00
-- url     : https://prove2.me/theorems/40ff7c7d-e9fb-5a8c-98b2-3cc59a400bd2
-- title:
--   Exercise627: otimes trianglelefteq prod
-- statement:
--   **Exercise 6.27 (1).** `(𝒟 ⊗ ℰ) ⊴ (𝒟 × ℰ)`.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise627.lean#L84-L86
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise627.lean#L84-L86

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

theorem Scott1980.Neighborhood.Exercise627.otimes_trianglelefteq_prod (D₀ D₁ : NeighborhoodSystem Str) :
    otimesTok D₀ D₁ ⊴ prodTok D₀ D₁ := by sorry
