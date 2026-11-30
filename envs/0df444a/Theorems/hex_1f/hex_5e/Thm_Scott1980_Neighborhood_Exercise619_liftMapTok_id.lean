-- Prove2me | Theorems.hex_1f.hex_5e.Thm_Scott1980_Neighborhood_Exercise619_liftMapTok_id
-- name    : Scott1980.Neighborhood.Exercise619.liftMapTok_id
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T18:32:18.351158+00:00
-- url     : https://prove2.me/theorems/1f5e5f9b-4d3b-5a62-ac37-5aebe6c31a95
-- title:
--   Exercise619: lift Map Tok id
-- statement:
--   **`(I_𝒟)_⊥ = I_{𝒟_⊥}`.**
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise626.lean#L275-L288
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise626.lean#L275-L288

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

theorem Scott1980.Neighborhood.Exercise619.liftMapTok_id : liftMapTok (idMap A.sys) = idMap (ScottSys.lift A).sys := by sorry
