-- Prove2me | solution 1 for Scott1980.Neighborhood.NeighborhoodSystem.PDmem_empty
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T04:59:24.283848+00:00
-- url     : https://prove2.me/submissions/d1843cc4-adbe-44d7-85e5-1b9645aaa454

import Definitions.hex_55.hex_74.Def_Scott1980_Neighborhood_Basic
import Definitions.hex_12.hex_e6.Def_Scott1980_Neighborhood_Exercise120
import Mathlib.Tactic
import Definitions.hex_b1.hex_7a.Def_Scott1980_Neighborhood_Definition79
import Theorems.hex_89.hex_2e.Thm_Scott1980_Neighborhood_NeighborhoodSystem_mem_PDunion

set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open Scott1980.Neighborhood.NeighborhoodSystem
variable {α : Type*} (V : NeighborhoodSystem α)
namespace Scott1980.Neighborhood.NeighborhoodSystem
theorem _root_.solution : V.PDmem ∅ := by
  refine ⟨[], ?_, ?_⟩
  · intro X hX; cases hX
  · ext z
    rw [mem_PDunion]
    constructor
    · intro h; exact absurd h (Set.notMem_empty z)
    · rintro ⟨X, hX, _⟩; cases hX
end Scott1980.Neighborhood.NeighborhoodSystem
