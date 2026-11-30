-- Prove2me | solution 2 for Scott1980.Neighborhood.Subsystem.isFinitaryProjection_retractionOfSubsystem
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T18:38:48.324898+00:00
-- url     : https://prove2.me/submissions/a0863c6c-e036-4758-a8ea-8fef1e712251

import Definitions.hex_69.hex_08.Def_Scott1980_Neighborhood_Proposition82
import Definitions.hex_3a.hex_02.Def_Scott1980_Neighborhood_Definition83
import Theorems.hex_e4.hex_81.Thm_Scott1980_Neighborhood_Subsystem_isProjection_retractionOfSubsystem
import Theorems.hex_6b.hex_db.Thm_Scott1980_Neighborhood_Subsystem_isFinitary_retractionOfSubsystem

set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem ApproximableMap
universe u
variable {α : Type u} {D E : NeighborhoodSystem α}
open Scott1980.Neighborhood.Subsystem
variable {h : D ◁ E}
namespace Scott1980.Neighborhood.Subsystem
theorem _root_.solution (h : D ◁ E) :
    IsFinitaryProjection (retractionOfSubsystem h) :=
  ⟨isProjection_retractionOfSubsystem h, isFinitary_retractionOfSubsystem h⟩
end Scott1980.Neighborhood.Subsystem
