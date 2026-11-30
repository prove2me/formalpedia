-- Prove2me | Theorems.hex_02.hex_b6.Thm_MeasureTheory_Continuous_comp_stronglyAdapted
-- name    : MeasureTheory.Continuous.comp_stronglyAdapted
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-28T02:37:37.667645+00:00
-- url     : https://prove2.me/theorems/02b6830a-a14b-4380-8943-21cb47070381
-- title:
--   Measure Theory Continuous: comp strongly Adapted
-- statement:
--   The source theorem `MeasureTheory.Continuous.comp_stronglyAdapted` is retained with its original mathematical proposition and hypotheses. Its formal statement is supplied from the certified source extraction.
-- source:
--   https://github.com/RemyDegenne/brownian-motion/blob/8fd8dc52830cdd07cf9cc8eadd533e284425fa6f/BrownianMotion/Auxiliary/Adapted.lean#L230-L233

import Definitions.hex_bc.hex_c3.Def_BrownianMotion_P2MCompat_Mathlib_Probability_Process_Indistinguishable_F001
import Definitions.hex_41.hex_c2.Def_BrownianMotion_P2MCompat_Mathlib_Probability_Process_Indistinguishable_F002
import Definitions.hex_d8.hex_4c.Def_BrownianMotion_StochasticIntegral_Cadlag_F000_BM8fd8dc52
import Definitions.hex_c4.hex_cf.Def_BrownianMotion_StochasticIntegral_Cadlag_F001_BM8fd8dc52
import Definitions.hex_32.hex_7c.Def_BrownianMotion_StochasticIntegral_Cadlag_F002
import Mathlib.MeasureTheory.Function.Piecewise
import Mathlib.Probability.Process.Adapted



open Filter Set TopologicalSpace Function MeasureTheory
open scoped NNReal ENNReal Topology

open MeasureTheory

variable {ι Ω β : Type*} {mΩ : MeasurableSpace Ω} [TopologicalSpace β]

variable [TopologicalSpace ι] [LinearOrder ι] [OrderTopology ι] [SecondCountableTopology ι]
  [MeasurableSpace ι] [OpensMeasurableSpace ι] [PseudoMetrizableSpace β] {X : ι → Ω → β}
  {τ : Ω → WithTop ι} {n : ι}



variable {Ω ι E : Type*} {mΩ : MeasurableSpace Ω} [Preorder ι] {𝓕 : Filtration ι mΩ}
  {X Y : ι → Ω → E} {P : Measure Ω} [TopologicalSpace E]

theorem MeasureTheory.Continuous.comp_stronglyAdapted {F : Type*} [TopologicalSpace F] {g : E → F}
    (hg : Continuous g) (hX : StronglyAdapted 𝓕 X) :
    StronglyAdapted 𝓕 (fun t ↦ g ∘ (X t)) := by sorry
