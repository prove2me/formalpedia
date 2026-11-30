-- Prove2me | solution 1 for ProbabilityTheory.mutualInfo_eq_entropy_sub_condEntropy
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-22T14:52:52.959806+00:00
-- url     : https://prove2.me/submissions/909daac7-608f-44f7-82cb-8b4a5db0f23d

module
public import Definitions.hex_77.hex_84.Def_LeanPool_ZhangYeungInequality_PFR_ForMathlib_ConditionalIndependence
public import Definitions.hex_e1.hex_bd.Def_LeanPool_ZhangYeungInequality_PFR_ForMathlib_Entropy_Kernel_MutualInfo
public import Definitions.hex_e0.hex_d3.Def_LeanPool_ZhangYeungInequality_PFR_ForMathlib_Uniform
public import Definitions.hex_18.hex_a0.Def_LeanPool_ZhangYeungInequality_PFR_Mathlib_MeasureTheory_Measure_Prod
public import Definitions.hex_da.hex_83.Def_LeanPool_ZhangYeungInequality_PFR_Mathlib_Probability_ConditionalProbability
public import Definitions.hex_9c.hex_a7.Def_LeanPool_ZhangYeungInequality_PFR_Mathlib_Probability_Independence_Basic
public import Definitions.hex_2f.hex_f1.Def_LeanPool_ZhangYeungInequality_PFR_ForMathlib_Entropy_Basic
public import Theorems.hex_15.hex_c0.Thm_ProbabilityTheory_Kernel_chain_rule
public import Theorems.hex_d4.hex_ef.Thm_ProbabilityTheory_Kernel_mutualInfo_def


set_option autoImplicit true
@[expose] public section
public section
open Function MeasureTheory Measure Real
open scoped ENNReal NNReal Topology ProbabilityTheory ZhangYeungPFR
open ProbabilityTheory
variable {Ω S T U T' : Type*} [mΩ : MeasurableSpace Ω] [MeasurableSpace S] [MeasurableSpace U]
  {X : Ω → S} {Y : Ω → T} {Z : Ω → U} {μ : Measure Ω}
variable [MeasurableSpace T]
variable [MeasurableSingletonClass S] [MeasurableSingletonClass T]
variable [Countable S] [Countable T]
namespace ProbabilityTheory
namespace _root_.ProbabilityTheory
theorem _root_.solution
    (hX : Measurable X) (hY : Measurable Y) (μ : Measure Ω)
    [IsZeroOrProbabilityMeasure μ] [FiniteRange X] [FiniteRange Y] :
    I[X : Y; μ] = H[X; μ] - H[X | Y; μ] := by
  rw [mutualInfo_def, chain_rule μ hX hY]
  abel
end _root_.ProbabilityTheory
end ProbabilityTheory
