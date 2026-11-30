-- Prove2me | solution 1 for MeasureTheory.AEStronglyAdapted.const
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-28T13:51:21.67439+00:00
-- url     : https://prove2.me/submissions/604a593c-612a-4d07-a213-2cbdf2b0a90c

import Definitions.hex_50.hex_8c.Def_SourceProof_eb76ddfde38e92e85f2a21b1
import Definitions.hex_a9.hex_fe.Def_BrownianMotion_Auxiliary_Adapted_F000



open Filter Set TopologicalSpace Function MeasureTheory
open scoped NNReal ENNReal Topology

open MeasureTheory

variable {ι Ω β : Type*} {mΩ : MeasurableSpace Ω} [TopologicalSpace β]

variable [TopologicalSpace ι] [LinearOrder ι] [OrderTopology ι] [SecondCountableTopology ι]
  [MeasurableSpace ι] [OpensMeasurableSpace ι] [PseudoMetrizableSpace β] {X : ι → Ω → β}
  {τ : Ω → WithTop ι} {n : ι}



variable {Ω ι E : Type*} {mΩ : MeasurableSpace Ω} [Preorder ι] {𝓕 : Filtration ι mΩ}
  {X Y : ι → Ω → E} {P : Measure Ω} [TopologicalSpace E]

theorem solution {c : E} : AEStronglyAdapted (fun _ _ ↦ c) 𝓕 P := by
  first
  | exact Prove2MeSourceProof.h_eb76ddfde38e92e85f2a21b1
  | apply Prove2MeSourceProof.h_eb76ddfde38e92e85f2a21b1 <;> assumption
