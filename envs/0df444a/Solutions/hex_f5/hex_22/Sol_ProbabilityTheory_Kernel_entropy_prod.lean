-- Prove2me | solution 1 for ProbabilityTheory.Kernel.entropy_prod
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-22T14:46:36.66869+00:00
-- url     : https://prove2.me/submissions/71b3dba7-07d0-4856-8242-c12f2801febc

module
public import Definitions.hex_5a.hex_07.Def_LeanPool_ZhangYeungInequality_PFR_ForMathlib_Entropy_Measure
public import Definitions.hex_66.hex_59.Def_LeanPool_ZhangYeungInequality_PFR_Mathlib_Probability_Kernel_Disintegration
public import Definitions.hex_77.hex_30.Def_LeanPool_ZhangYeungInequality_PFR_Mathlib_MeasureTheory_Integral_Lebesgue_Basic
public import Definitions.hex_66.hex_69.Def_LeanPool_ZhangYeungInequality_PFR_Mathlib_MeasureTheory_Integral_Lebesgue_Countable
public import Definitions.hex_b4.hex_39.Def_LeanPool_ZhangYeungInequality_PFR_Mathlib_MeasureTheory_Measure_Real
public import Mathlib.MeasureTheory.Integral.Prod
public import Definitions.hex_c5.hex_28.Def_LeanPool_ZhangYeungInequality_PFR_ForMathlib_Entropy_Kernel_Basic
public import Theorems.hex_fd.hex_3d.Thm_ProbabilityTheory_Kernel_entropy_zero_measure
public import Theorems.hex_d9.hex_a8.Thm_ProbabilityTheory_Kernel_entropy_zero_kernel
public import Theorems.hex_fe.hex_92.Thm_ProbabilityTheory_Kernel_entropy_congr
public import Theorems.hex_9e.hex_57.Thm_ProbabilityTheory_Kernel_entropy_const
public import Theorems.hex_8c.hex_45.Thm_ProbabilityTheory_Kernel_entropy_deterministic
public import Theorems.hex_f5.hex_44.Thm_ProbabilityTheory_Kernel_entropy_compProd_deterministic
public import Theorems.hex_19.hex_0f.Thm_ProbabilityTheory_Kernel_nonempty_of_isProbabilityMeasure_of_isMarkovKernel
public import Theorems.hex_15.hex_c0.Thm_ProbabilityTheory_Kernel_chain_rule
public import Theorems.hex_a2.hex_76.Thm_ProbabilityTheory_Kernel_entropy_prodMkRight
public import Theorems.hex_d5.hex_97.Thm_ProbabilityTheory_Kernel_entropy_prodMkLeft
public import Theorems.hex_c1.hex_8e.Thm_P2M_MeasureTheory_Measure_dirac_real_apply__5ab26a8900c7
public import Theorems.hex_25.hex_14.Thm_ProbabilityTheory_Kernel_condKernel_prod_ae_eq
attribute [local simp] P2M_MeasureTheory_Measure_dirac_real_apply__5ab26a8900c7


attribute [local simp] ProbabilityTheory.Kernel.entropy_zero_measure
attribute [local simp] ProbabilityTheory.Kernel.entropy_zero_kernel
attribute [local simp] ProbabilityTheory.Kernel.entropy_const
attribute [local simp] ProbabilityTheory.Kernel.entropy_deterministic
attribute [local simp] ProbabilityTheory.Kernel.entropy_compProd_deterministic
attribute [local simp] ProbabilityTheory.Kernel.entropy_prodMkRight
attribute [local simp] ProbabilityTheory.Kernel.entropy_prodMkLeft

set_option autoImplicit true
@[expose] public section
public section
open Real MeasureTheory
open scoped ENNReal NNReal Topology ProbabilityTheory
open ProbabilityTheory ProbabilityTheory.Kernel
variable {Ω S T U : Type*} [mΩ : MeasurableSpace Ω]
  [MeasurableSpace S] [MeasurableSpace T] [MeasurableSpace U]
variable [Countable S] [MeasurableSingletonClass S] [Countable T]
    [MeasurableSingletonClass T] [Countable U] [MeasurableSingletonClass U]
namespace ProbabilityTheory.Kernel
theorem _root_.solution {κ : Kernel T S} {η : Kernel T U} [IsMarkovKernel κ] [IsMarkovKernel η]
    {μ : Measure T} [IsZeroOrProbabilityMeasure μ] [FiniteSupport μ]
    (hκ : AEFiniteKernelSupport κ μ) (hη : AEFiniteKernelSupport η μ) :
    Hk[κ ×ₖ η, μ] = Hk[κ, μ] + Hk[η, μ] := by
  rcases eq_zero_or_isProbabilityMeasure μ with rfl | hμ
  · simp
  have : Nonempty U := nonempty_of_isProbabilityMeasure_of_isMarkovKernel μ η
  rw [chain_rule (hκ.prod hη), fst_prod,
    entropy_congr (condKernel_prod_ae_eq _ _), entropy_prodMkRight hκ]
end ProbabilityTheory.Kernel
