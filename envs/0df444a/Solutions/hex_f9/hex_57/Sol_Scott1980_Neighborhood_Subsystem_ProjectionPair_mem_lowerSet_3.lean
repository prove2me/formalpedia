-- Prove2me | solution 3 for Scott1980.Neighborhood.Subsystem.ProjectionPair.mem_lowerSet
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T05:59:17.342198+00:00
-- url     : https://prove2.me/submissions/8a5be152-6411-4d88-83fd-65709dcd1374

import Definitions.hex_82.hex_d6.Def_Scott1980_Neighborhood_Proposition612
import Definitions.hex_51.hex_ea.Def_Scott1980_Neighborhood_Exercise625
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem ApproximableMap Subsystem
variable {α : Type*} {D E : NeighborhoodSystem α}
open Scott1980.Neighborhood.Subsystem Scott1980.Neighborhood.Subsystem.ProjectionPair
theorem solution (P : ProjectionPair D E) {y : E.Element} {x : D.Element} :
    x ∈ P.lowerSet y ↔ P.inj.toElementMap x ≤ y := by 
  exact Iff.rfl
