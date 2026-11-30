-- Prove2me | solution 1 for ProbabilityTheory.SimpleProcess.isStronglyPredictable
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-28T21:02:46.641079+00:00
-- url     : https://prove2.me/submissions/cc6c9e24-1781-4f65-b46a-a85fe2bfb274

import Definitions.hex_0c.hex_c7.Def_BrownianMotion_StochasticIntegral_SimpleProcess_F004
import Theorems.hex_13.hex_8e.Thm_MeasureTheory_stoppedValue_add
import Theorems.hex_5c.hex_ee.Thm_ProbabilityTheory_SimpleProcess_measurable_value
open MeasureTheory Finset Filter ContinuousLinearMap
open scoped ENNReal Topology
open ProbabilityTheory
variable {ι Ω E : Type*} [LinearOrder ι] [OrderBot ι] {mΩ : MeasurableSpace Ω}
variable [NormedAddCommGroup E] [mE : MeasurableSpace E]
variable [NormedSpace ℝ E] [BorelSpace E] [SecondCountableTopology E]
variable {𝓕 : Filtration ι mΩ}
attribute [local measurability]
  measurableSet_predictable_singleton_bot_prod
  measurableSet_predictable_Ioi_prod
  measurableSet_predictable_Ioc_prod
namespace ElementaryPredictableSet
end ElementaryPredictableSet
namespace SimpleProcess
section Module
end Module
section ToFun
end ToFun
variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
variable {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
section Assoc
section Bilin
variable [MeasurableSpace F] [BorelSpace F] [SecondCountableTopology F]
variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
variable {I : Type*} [NormedAddCommGroup I] [NormedSpace ℝ I]
variable {J : Type*} [NormedAddCommGroup J] [NormedSpace ℝ J]
variable [MeasurableSpace J] [BorelSpace J] [SecondCountableTopology J]
end Bilin
section Comp
variable [SecondCountableTopology (F →L[ℝ] G)]
variable [SecondCountableTopology (E →L[ℝ] F)]
variable [SecondCountableTopology (E →L[ℝ] G)]
omit mE [SecondCountableTopology E]
end Comp
section SMul
end SMul
end Assoc
end SimpleProcess
section Indicator
namespace ElementaryPredictableSet
variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
variable {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
open scoped SimpleProcess
end ElementaryPredictableSet
end Indicator
namespace ElementaryPredictableSet
end ElementaryPredictableSet
open ProbabilityTheory.SimpleProcess
theorem solution (V : SimpleProcess E 𝓕) : IsStronglyPredictable 𝓕 V := by
  apply Measurable.stronglyMeasurable
  apply Measurable.add
  · change Measurable[𝓕.predictable] ({a : ι × Ω | a.1 = ⊥}.indicator fun a ↦ V.valueBot a.2)
    apply Measurable.indicator
    · intro s hs
      suffices MeasurableSet[𝓕.predictable] (({⊥} ∪ Set.Ioi ⊥) ×ˢ (V.valueBot ⁻¹' s)) by
        convert this
        ext; simp
      rw [Set.union_prod]
      measurability
    · suffices MeasurableSet[𝓕.predictable] ({⊥} ×ˢ Set.univ) by
        rw [show {a : ι × Ω | a.1 = ⊥} = {⊥} ×ˢ Set.univ by
          ext ⟨i, ω⟩; simp]
        exact this
      measurability
  · apply measurable_sum
    intro p hp s hs
    suffices MeasurableSet[𝓕.predictable]
        ((Set.Ioc p.1 p.2)ᶜ ×ˢ ((fun _ ↦ 0) ⁻¹' s) ∪ Set.Ioc p.1 p.2 ×ˢ (V.value p ⁻¹' s)) by
      convert this
      ext ⟨i, ω⟩
      simp only [Set.indicator, Set.mem_preimage, Set.mem_union, Set.mem_prod, Set.mem_compl_iff]
      split_ifs with h <;> simp [h]
    apply MeasurableSet.union
    · have : (Set.Ioc p.1 p.2)ᶜ = {⊥} ∪ Set.Ioc ⊥ p.1 ∪ Set.Ioi p.2 := by
        rw [Set.compl_Ioc, ← Set.Icc_bot, ← Set.Ioc_union_left bot_le, Set.union_comm {⊥}]
      rw [this, Set.union_prod, Set.union_prod]
      measurability
    · measurability
