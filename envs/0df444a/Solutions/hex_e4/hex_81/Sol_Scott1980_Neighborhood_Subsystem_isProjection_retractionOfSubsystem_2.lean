-- Prove2me | solution 2 for Scott1980.Neighborhood.Subsystem.isProjection_retractionOfSubsystem
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T18:38:05.508438+00:00
-- url     : https://prove2.me/submissions/966b9481-a0d3-464e-8a64-971a539325dc

import Definitions.hex_69.hex_08.Def_Scott1980_Neighborhood_Proposition82
import Definitions.hex_3a.hex_02.Def_Scott1980_Neighborhood_Definition83
import Theorems.hex_92.hex_0f.Thm_Scott1980_Neighborhood_Subsystem_retractionOfSubsystem_le_idMap
import Theorems.hex_bb.hex_39.Thm_Scott1980_Neighborhood_Subsystem_isRetraction_retractionOfSubsystem


set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem ApproximableMap
universe u
variable {α : Type u} {D E : NeighborhoodSystem α}
open Scott1980.Neighborhood.Subsystem
variable {h : D ◁ E}
namespace Scott1980.Neighborhood.Subsystem
theorem _root_.solution (h : D ◁ E) :
    IsProjection (retractionOfSubsystem h) :=
  ⟨isRetraction_retractionOfSubsystem h, retractionOfSubsystem_le_idMap h⟩
end Scott1980.Neighborhood.Subsystem
