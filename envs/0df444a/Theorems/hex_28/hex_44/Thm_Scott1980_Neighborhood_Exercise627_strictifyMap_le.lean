-- Prove2me | Theorems.hex_28.hex_44.Thm_Scott1980_Neighborhood_Exercise627_strictifyMap_le
-- name    : Scott1980.Neighborhood.Exercise627.strictifyMap_le
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T18:25:30.06944+00:00
-- url     : https://prove2.me/theorems/2844891d-2b43-5141-8644-213feb69e07c
-- title:
--   Exercise627: strictify Map le
-- statement:
--   The Exercise627 construction uses the strictify Map le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise627.lean#L363-L363
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise627.lean#L363-L363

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

theorem Scott1980.Neighborhood.Exercise627.strictifyMap_le (g : ApproximableMap V₀ V₁) : strictifyMap g ≤ g := by sorry
