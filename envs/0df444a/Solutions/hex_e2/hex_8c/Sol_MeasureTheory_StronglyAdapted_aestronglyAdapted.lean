-- Prove2me | solution 1 for MeasureTheory.StronglyAdapted.aestronglyAdapted
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-28T14:05:25.619053+00:00
-- url     : https://prove2.me/submissions/9e6641f0-b811-41e2-93ff-acc750bd3d83

import Definitions.hex_bb.hex_90.Def_SourceProof_f3d96f5643416d4d7e096d52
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

theorem solution (hX : StronglyAdapted 𝓕 X) :
    AEStronglyAdapted X 𝓕 P := by
  first
  | exact Prove2MeSourceProof.h_f3d96f5643416d4d7e096d52
  | apply Prove2MeSourceProof.h_f3d96f5643416d4d7e096d52 <;> assumption
