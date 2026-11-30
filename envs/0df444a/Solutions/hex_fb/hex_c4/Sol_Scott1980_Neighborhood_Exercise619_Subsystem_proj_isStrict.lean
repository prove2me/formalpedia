-- Prove2me | solution 1 for Scott1980.Neighborhood.Exercise619.Subsystem.proj_isStrict
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T23:46:04.984124+00:00
-- url     : https://prove2.me/submissions/446d64ee-b069-4b0a-a7b4-074d65f7a29b

import Definitions.hex_fd.hex_e3.Def_Scott1980_Neighborhood_Exercise621
import Definitions.hex_34.hex_44.Def_Scott1980_Neighborhood_Theorem69
import Definitions.hex_dd.hex_4c.Def_Scott1980_Neighborhood_Exercise623
import Theorems.hex_ce.hex_24.Thm_Scott1980_Neighborhood_Subsystem_antisymm


set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem ApproximableMap Scott1980.Neighborhood.Exercise619
open Scott1980.Neighborhood.Example62 Scott1980.Neighborhood.ExampleB Scott1980.Neighborhood.Exercise510
open Scott1980.Neighborhood.Exercise619
namespace Scott1980.Neighborhood.Exercise619
namespace Subsystem
theorem _root_.solution {α : Type*} {D E : NeighborhoodSystem α} (h : D ◁ E) :
    IsStrict h.proj := by
  intro X hrel
  rw [Subsystem.proj_rel] at hrel
  obtain ⟨_, hXD, hsub⟩ := hrel
  exact Set.Subset.antisymm (D.sub_master hXD) (by rw [h.master_eq]; exact hsub)
end Subsystem
end Scott1980.Neighborhood.Exercise619
