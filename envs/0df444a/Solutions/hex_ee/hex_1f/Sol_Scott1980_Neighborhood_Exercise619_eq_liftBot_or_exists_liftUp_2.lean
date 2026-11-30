-- Prove2me | solution 2 for Scott1980.Neighborhood.Exercise619.eq_liftBot_or_exists_liftUp
-- status  : ACCEPTED   (prove)
-- author  : @martelus trismortuus
-- created : 2026-11-30T05:17:20.9863+00:00
-- url     : https://prove2.me/submissions/4581550a-e4f9-4d5c-9f58-15abaf79f697

import Definitions.hex_fd.hex_e3.Def_Scott1980_Neighborhood_Exercise621
import Definitions.hex_e3.hex_10.Def_Scott1980_Neighborhood_Exercise626
import Mathlib.Tactic
set_option maxHeartbeats 1000000

set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem ApproximableMap Scott1980.Neighborhood.Exercise619
open Scott1980.Neighborhood.Example62 Scott1980.Neighborhood.ExampleB
open Scott1980.Neighborhood.Exercise510
open Scott1980.Neighborhood.Exercise619
variable {D : NeighborhoodSystem Str}
variable {hD : ∀ X, D.mem X → X.Nonempty}
theorem _root_.solution (z : (liftTok D hD).Element) :
    z = liftBot D hD ∨ ∃ x : D.Element, z = liftUp (hD := hD) x  := by
  by_cases hz : z.mem (embBit false D.master)
  · right
    refine ⟨unlift z hz, ?_⟩
    apply NeighborhoodSystem.Element.ext
    intro W
    constructor
    · intro hW
      rcases z.sub hW with h0 | ⟨X, hX, rfl⟩
      · exact Or.inl h0
      · exact Or.inr ⟨X, hW, rfl⟩
    · rintro (rfl | ⟨X, hX, rfl⟩)
      · exact z.master_mem
      · exact hX
  · left
    apply NeighborhoodSystem.Element.ext
    intro W
    constructor
    · intro hW
      rcases z.sub hW with h0 | ⟨X, hX, rfl⟩
      · exact h0
      · exact absurd (z.up_mem hW (liftTok_mem_embF (hD := hD) D.master_mem)
          (embBit_subset.mpr (D.sub_master hX))) hz
    · intro h
      have : W = liftTokMaster D := h
      rw [this]; exact z.master_mem

