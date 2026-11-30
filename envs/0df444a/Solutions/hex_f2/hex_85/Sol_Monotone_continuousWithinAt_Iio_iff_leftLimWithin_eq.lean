-- Prove2me | solution 1 for Monotone.continuousWithinAt_Iio_iff_leftLimWithin_eq
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-28T20:36:31.312239+00:00
-- url     : https://prove2.me/submissions/cd67b777-c52e-4654-89a7-cc88ef0901fc

import Definitions.hex_05.hex_a5.Def_BrownianMotion_Auxiliary_LeftLimWithin_F000_BM8fd8dc52
import Theorems.hex_a1.hex_16.Thm_Monotone_tendsto_leftLimWithin
import Theorems.hex_b2.hex_a0.Thm_leftLimWithin_eq_of_eq_bot


  
                                                     
                                                                   
                     
  

open Set Filter

open Topology

section

variable {α β : Type*} [LinearOrder α] [TopologicalSpace β]

open Function

end

open Function

open Monotone

variable {α β : Type*} [LinearOrder α] [ConditionallyCompleteLinearOrder β] [TopologicalSpace β]
  [OrderTopology β] {f : α → β} (hf : Monotone f) {s : Set α} {x y : α}
include hf

variable [TopologicalSpace α] [OrderTopology α]
theorem solution :
    ContinuousWithinAt f (Iio x ∩ s) x ↔ leftLimWithin f s x = f x := by
  rcases eq_or_neBot (𝓝[Iio x ∩ s] x) with h' | h'
  · simp [leftLimWithin_eq_of_eq_bot f h', ContinuousWithinAt, h']
  refine ⟨fun h => tendsto_nhds_unique (hf.tendsto_leftLimWithin x) h.tendsto, fun h => ?_⟩
  have := hf.tendsto_leftLimWithin (s := s) x
  rwa [h] at this
