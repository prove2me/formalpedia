-- Prove2me | Theorems.hex_02.hex_3f.Thm_Scott1980_Neighborhood_Exercise619_lift_oplus_lift_iso_sum
-- name    : Scott1980.Neighborhood.Exercise619.lift_oplus_lift_iso_sum
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T18:32:28.355989+00:00
-- url     : https://prove2.me/theorems/023f8ca7-47e8-50b2-a330-a3630a44d445
-- title:
--   Exercise619: lift oplus lift iso sum
-- statement:
--   **Exercise 6.26 — `𝒟_⊥ ⊕ ℰ_⊥ ≅ 𝒟 + ℰ`.** Coalescing the fresh bottoms of the two lifts
--   reproduces the separated sum.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise626.lean#L563-L564
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise626.lean#L563-L564

import Definitions.hex_fd.hex_e3.Def_Scott1980_Neighborhood_Exercise621
import Definitions.hex_e3.hex_10.Def_Scott1980_Neighborhood_Exercise626
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem ApproximableMap Scott1980.Neighborhood.Exercise619
open Scott1980.Neighborhood.Example62 Scott1980.Neighborhood.ExampleB
open Scott1980.Neighborhood.Exercise510
open Scott1980.Neighborhood.Exercise619
variable {D : NeighborhoodSystem Str}
variable {hD : ∀ X, D.mem X → X.Nonempty}
variable {A B C : ScottSys}
variable {D E : ScottSys}

theorem Scott1980.Neighborhood.Exercise619.lift_oplus_lift_iso_sum :
    (D.lift.oplus E.lift).sys ≅ᴰ (D.sum E).sys := by sorry
