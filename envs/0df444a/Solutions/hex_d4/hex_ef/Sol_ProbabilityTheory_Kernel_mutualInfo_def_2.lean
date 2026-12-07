-- Prove2me | solution 2 for ProbabilityTheory.Kernel.mutualInfo_def
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T14:58:51.727895+00:00
-- url     : https://prove2.me/submissions/ec9e0ef8-ccce-4ca7-a925-c8eeb9177039

module
public import Definitions.hex_81.hex_37.Def_LeanPool_ZhangYeungInequality_PFR_Mathlib_Probability_Kernel_Composition_Comp
public import Definitions.hex_c5.hex_28.Def_LeanPool_ZhangYeungInequality_PFR_ForMathlib_Entropy_Kernel_Basic
public import Definitions.hex_e1.hex_bd.Def_LeanPool_ZhangYeungInequality_PFR_ForMathlib_Entropy_Kernel_MutualInfo
public import Theorems.hex_3c.hex_0d.Thm_ProbabilityTheory_Kernel_AEFiniteKernelSupport_snd

set_option autoImplicit true
@[expose] public section
public section
open Function MeasureTheory Real
open scoped ENNReal NNReal Topology ProbabilityTheory
open ProbabilityTheory ProbabilityTheory.Kernel
variable {Ω S T U V : Type*} [mΩ : MeasurableSpace Ω]
  [MeasurableSpace S] [MeasurableSpace T] [MeasurableSpace U] [MeasurableSpace V]
  {κ : Kernel T S} {μ : Measure T} {X : Ω → S} {Y : Ω → U}
theorem solution (κ : Kernel T (S × U)) (μ : Measure T) :
    Ik[κ, μ] = Hk[fst κ, μ] + Hk[snd κ, μ] - Hk[κ, μ] := by 
  first | rfl | (ext; rfl) | (ext _; rfl) | (ext _ _; rfl)
