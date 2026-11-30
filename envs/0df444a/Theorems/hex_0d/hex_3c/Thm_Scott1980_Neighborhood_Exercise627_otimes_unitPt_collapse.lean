-- Prove2me | Theorems.hex_0d.hex_3c.Thm_Scott1980_Neighborhood_Exercise627_otimes_unitPt_collapse
-- name    : Scott1980.Neighborhood.Exercise627.otimes_unitPt_collapse
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T18:28:03.494646+00:00
-- url     : https://prove2.me/theorems/0d3cfb8f-2a4b-403f-ab31-af8314c2cc8e
-- title:
--   Exercise627: otimes unit Pt collapse
-- statement:
--   With the unit second factor, the smash `twoPt ⊗ 𝟙` collapses to its master.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise627.lean#L555-L559
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise627.lean#L555-L559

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

theorem Scott1980.Neighborhood.Exercise627.otimes_unitPt_collapse :
    ∀ W, (otimesTok twoPt unitPt).mem W → W = (otimesTok twoPt unitPt).master := by sorry
