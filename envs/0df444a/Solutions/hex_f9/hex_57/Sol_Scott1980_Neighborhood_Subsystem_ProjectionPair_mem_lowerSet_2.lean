-- Prove2me | solution 2 for Scott1980.Neighborhood.Subsystem.ProjectionPair.mem_lowerSet
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T23:46:23.43214+00:00
-- url     : https://prove2.me/submissions/5e6f8316-019d-4a66-b7d6-0f0b25339948

import Definitions.hex_82.hex_d6.Def_Scott1980_Neighborhood_Proposition612
import Definitions.hex_51.hex_ea.Def_Scott1980_Neighborhood_Exercise625

set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem ApproximableMap Subsystem
variable {α : Type*} {D E : NeighborhoodSystem α}
open Scott1980.Neighborhood.Subsystem Scott1980.Neighborhood.Subsystem.ProjectionPair
namespace Scott1980.Neighborhood.Subsystem.ProjectionPair
theorem _root_.solution (P : ProjectionPair D E) {y : E.Element} {x : D.Element} :
    x ∈ P.lowerSet y ↔ P.inj.toElementMap x ≤ y := Iff.rfl
end Scott1980.Neighborhood.Subsystem.ProjectionPair
