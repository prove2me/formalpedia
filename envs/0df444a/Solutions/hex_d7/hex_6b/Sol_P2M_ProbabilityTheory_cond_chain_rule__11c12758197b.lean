-- Prove2me | solution 1 for P2M_ProbabilityTheory_cond_chain_rule__11c12758197b
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-22T15:05:15.079415+00:00
-- url     : https://prove2.me/submissions/703d2b5f-0604-4194-ba16-c879d8513f0d

module
public import Definitions.hex_77.hex_84.Def_LeanPool_ZhangYeungInequality_PFR_ForMathlib_ConditionalIndependence
public import Definitions.hex_e1.hex_bd.Def_LeanPool_ZhangYeungInequality_PFR_ForMathlib_Entropy_Kernel_MutualInfo
public import Definitions.hex_e0.hex_d3.Def_LeanPool_ZhangYeungInequality_PFR_ForMathlib_Uniform
public import Definitions.hex_18.hex_a0.Def_LeanPool_ZhangYeungInequality_PFR_Mathlib_MeasureTheory_Measure_Prod
public import Definitions.hex_da.hex_83.Def_LeanPool_ZhangYeungInequality_PFR_Mathlib_Probability_ConditionalProbability
public import Definitions.hex_9c.hex_a7.Def_LeanPool_ZhangYeungInequality_PFR_Mathlib_Probability_Independence_Basic
public import Definitions.hex_2f.hex_f1.Def_LeanPool_ZhangYeungInequality_PFR_ForMathlib_Entropy_Basic
public import Theorems.hex_7a.hex_b2.Thm_ProbabilityTheory_condEntropy_two_eq_kernel_entropy
public import Theorems.hex_80.hex_4a.Thm_MeasureTheory_Measure_pi_eval_preimage
public import Theorems.hex_21.hex_a4.Thm_MeasureTheory_Measure_pi_pi_set
public import Theorems.hex_c1.hex_8e.Thm_P2M_MeasureTheory_Measure_dirac_real_apply__5ab26a8900c7
public import Theorems.hex_fa.hex_24.Thm_ProbabilityTheory_IdentDistrib_prodMk
public import Theorems.hex_ce.hex_22.Thm_ProbabilityTheory_Kernel_aefiniteKernelSupport_condDistrib
public import Theorems.hex_15.hex_c0.Thm_ProbabilityTheory_Kernel_chain_rule
public import Theorems.hex_f5.hex_44.Thm_ProbabilityTheory_Kernel_entropy_compProd_deterministic
public import Theorems.hex_fe.hex_92.Thm_ProbabilityTheory_Kernel_entropy_congr
public import Theorems.hex_9e.hex_57.Thm_ProbabilityTheory_Kernel_entropy_const
public import Theorems.hex_8c.hex_45.Thm_ProbabilityTheory_Kernel_entropy_deterministic
public import Theorems.hex_f5.hex_22.Thm_ProbabilityTheory_Kernel_entropy_prod
public import Theorems.hex_d5.hex_97.Thm_ProbabilityTheory_Kernel_entropy_prodMkLeft
public import Theorems.hex_a2.hex_76.Thm_ProbabilityTheory_Kernel_entropy_prodMkRight
public import Theorems.hex_d9.hex_a8.Thm_ProbabilityTheory_Kernel_entropy_zero_kernel
public import Theorems.hex_fd.hex_3d.Thm_ProbabilityTheory_Kernel_entropy_zero_measure
public import Theorems.hex_aa.hex_45.Thm_ProbabilityTheory_Kernel_swapRight_deleteMiddle_reverse
public import Theorems.hex_06.hex_05.Thm_ProbabilityTheory_Kernel_swapRight_deleteRight_reverse
public import Theorems.hex_5a.hex_86.Thm_ProbabilityTheory_Kernel_swapRight_snd_reverse
public import Theorems.hex_38.hex_41.Thm_ProbabilityTheory_condDistrib_fst_ae_eq
public import Theorems.hex_7c.hex_2a.Thm_ProbabilityTheory_identDistrib_id
public import Theorems.hex_c0.hex_23.Thm_ProbabilityTheory_indepFun_zero_measure
public import Theorems.hex_e8.hex_82.Thm_prod_eq
attribute [local simp] MeasureTheory.Measure.pi_eval_preimage
attribute [local simp] MeasureTheory.Measure.pi_pi_set
attribute [local simp] P2M_MeasureTheory_Measure_dirac_real_apply__5ab26a8900c7
attribute [local simp] ProbabilityTheory.Kernel.entropy_compProd_deterministic
attribute [local simp] ProbabilityTheory.Kernel.entropy_const
attribute [local simp] ProbabilityTheory.Kernel.entropy_deterministic
attribute [local simp] ProbabilityTheory.Kernel.entropy_prod
attribute [local simp] ProbabilityTheory.Kernel.entropy_prodMkLeft
attribute [local simp] ProbabilityTheory.Kernel.entropy_prodMkRight
attribute [local simp] ProbabilityTheory.Kernel.entropy_zero_kernel
attribute [local simp] ProbabilityTheory.Kernel.entropy_zero_measure
attribute [local simp] ProbabilityTheory.Kernel.swapRight_deleteMiddle_reverse
attribute [local simp] ProbabilityTheory.Kernel.swapRight_deleteRight_reverse
attribute [local simp] ProbabilityTheory.Kernel.swapRight_snd_reverse
attribute [local simp] ProbabilityTheory.identDistrib_id
attribute [local simp] ProbabilityTheory.indepFun_zero_measure
attribute [local simp] prod_eq



set_option autoImplicit true
@[expose] public section
public section
open Function MeasureTheory Measure Real
open scoped ENNReal NNReal Topology ProbabilityTheory ZhangYeungPFR
open ProbabilityTheory
variable {Ω S T U T' : Type*} [mΩ : MeasurableSpace Ω] [MeasurableSpace S] [MeasurableSpace U]
  {X : Ω → S} {Y : Ω → T} {Z : Ω → U} {μ : Measure Ω}
variable [MeasurableSpace T]
variable [Countable S] [MeasurableSingletonClass S]
  [Countable T] [MeasurableSingletonClass T]
variable [Countable U] [MeasurableSingletonClass U]
namespace ProbabilityTheory
namespace _root_.ProbabilityTheory
theorem _root_.solution (μ : Measure Ω) [IsZeroOrProbabilityMeasure μ]
    (hX : Measurable X) (hY : Measurable Y) (hZ : Measurable Z)
    [FiniteRange X] [FiniteRange Y] [FiniteRange Z] :
    H[⟨X, Y⟩ | Z; μ] = H[X | Z; μ] + H[Y | ⟨X, Z⟩; μ] := by
  rcases eq_zero_or_isProbabilityMeasure μ with rfl | hμ
  · simp
  have : Nonempty S := Nonempty.map X (μ.nonempty_of_neZero)
  have : Nonempty T := Nonempty.map Y (μ.nonempty_of_neZero)
  rw [condEntropy_eq_kernel_entropy (hX.prodMk hY) hZ, Kernel.chain_rule]
  · congr 1
    · rw [condEntropy_eq_kernel_entropy hX hZ]
      refine Kernel.entropy_congr ?_
      exact condDistrib_fst_ae_eq hX hY hZ μ
    · rw [condEntropy_two_eq_kernel_entropy hY hX hZ]
  exact Kernel.aefiniteKernelSupport_condDistrib _ _ μ (by measurability) (by measurability)
end _root_.ProbabilityTheory
end ProbabilityTheory
