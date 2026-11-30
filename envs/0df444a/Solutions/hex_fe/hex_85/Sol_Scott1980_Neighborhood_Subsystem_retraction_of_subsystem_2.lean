-- Prove2me | solution 2 for Scott1980.Neighborhood.Subsystem.retraction_of_subsystem
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T00:07:56.37382+00:00
-- url     : https://prove2.me/submissions/87a9ea58-3ebe-4f2e-a535-bacf2a156c74

import Definitions.hex_74.hex_79.Def_Scott1980_Neighborhood_Definition81
import Definitions.hex_82.hex_d6.Def_Scott1980_Neighborhood_Proposition612
import Definitions.hex_69.hex_08.Def_Scott1980_Neighborhood_Proposition82
import Theorems.hex_bb.hex_39.Thm_Scott1980_Neighborhood_Subsystem_isRetraction_retractionOfSubsystem

set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem ApproximableMap
variable {α : Type*} {D E : NeighborhoodSystem α}
open Scott1980.Neighborhood.Subsystem
namespace Scott1980.Neighborhood.Subsystem
theorem _root_.solution (h : D ◁ E) :
    IsRetraction (retractionOfSubsystem h) ∧
      Nonempty (D.Element ≃o {y : E.Element // (retractionOfSubsystem h).toElementMap y = y}) :=
  ⟨isRetraction_retractionOfSubsystem h, ⟨elementIso h⟩⟩
end Scott1980.Neighborhood.Subsystem
