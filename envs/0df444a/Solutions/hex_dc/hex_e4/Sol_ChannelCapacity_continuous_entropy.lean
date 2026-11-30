-- Prove2me | solution 1 for ChannelCapacity.continuous_entropy
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-20T21:43:46.480729+00:00
-- url     : https://prove2.me/submissions/26192133-e321-4447-b605-736ea5857523

module
public import Definitions.hex_a8.hex_c3.Def_LeanPool_ChannelCapacity_Capacity
public import Definitions.hex_91.hex_8a.Def_LeanPool_ChannelCapacity_ChainRule
public import Definitions.hex_a1.hex_bf.Def_LeanPool_ChannelCapacity_KernelCompositionKullbackLeibler
public import Definitions.hex_d9.hex_4a.Def_LeanPool_ChannelCapacity_StrictConcavity
public import Mathlib.MeasureTheory.Measure.Prokhorov
public import Mathlib.Probability.Kernel.Composition.MeasureComp
public import Definitions.hex_6c.hex_9c.Def_LeanPool_ChannelCapacity_Finite
public import Theorems.hex_11.hex_e0.Thm_ChannelCapacity_continuous_toReal_apply_singleton
public import Theorems.hex_64.hex_89.Thm_ChannelCapacity_Kernel_priorPushforward_dirac
public import Theorems.hex_ab.hex_ac.Thm_ChannelCapacity_Kernel_priorPushforward_id
public import Theorems.hex_2f.hex_fe.Thm_ChannelCapacity_independentJointLaw_toMeasure
public import Theorems.hex_fb.hex_62.Thm_ChannelCapacity_jointLaw_toMeasure
public import Theorems.hex_4f.hex_f9.Thm_ChannelCapacity_outputPrior_toMeasure
public import Theorems.hex_84.hex_14.Thm_ProbabilityMeasure_convexCombination_toMeasure
attribute [local simp] ChannelCapacity.Kernel.priorPushforward_dirac
attribute [local simp] ChannelCapacity.Kernel.priorPushforward_id
attribute [local simp] ChannelCapacity.independentJointLaw_toMeasure
attribute [local simp] ChannelCapacity.jointLaw_toMeasure
attribute [local simp] ChannelCapacity.outputPrior_toMeasure
attribute [local simp] ProbabilityMeasure.convexCombination_toMeasure



set_option autoImplicit true
@[expose] public section
public section
open MeasureTheory
open ProbabilityTheory
open scoped BigOperators ENNReal
open ChannelCapacity
variable {α β : Type*} [Fintype α] [Fintype β] [MeasurableSpace α] [MeasurableSpace β]
  [MeasurableSingletonClass α] [MeasurableSingletonClass β]
variable [TopologicalSpace α] [TopologicalSpace β]
  [DiscreteTopology α] [DiscreteTopology β]
  [BorelSpace α] [BorelSpace β]
  [CompactSpace α] [CompactSpace β]
namespace ChannelCapacity
theorem _root_.solution :
    Continuous fun p : ProbabilityMeasure α => ProbabilityMeasure.entropy p := by
  simpa [ProbabilityMeasure.entropy] using
    (continuous_finsetSum (s := Finset.univ) fun a _ha =>
      Real.continuous_negMulLog.comp (continuous_toReal_apply_singleton a))
end ChannelCapacity
