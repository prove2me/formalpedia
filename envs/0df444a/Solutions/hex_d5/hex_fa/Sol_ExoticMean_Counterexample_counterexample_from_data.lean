-- Prove2me | solution 1 for ExoticMean.Counterexample.counterexample_from_data
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T20:23:15.982629+00:00
-- url     : https://prove2.me/submissions/7524aa0b-60fa-4fd4-991a-90f242a17b62

module
public import Definitions.hex_65.hex_6f.Def_ALCS_Definitions
public import Definitions.hex_1f.hex_c7.Def_ALCS_Examples_Periodization
public import Definitions.hex_41.hex_15.Def_ALCS_Examples_NoRepresentation
public import Theorems.hex_8d.hex_89.Thm_ExoticMean_Counterexample_LocalControlData_system_T
public import Theorems.hex_be.hex_eb.Thm_ExoticMean_Counterexample_LocalControlData_kappa
public import Theorems.hex_0c.hex_5c.Thm_ExoticMean_Counterexample_not_integral_of_smallIndicators
public import Theorems.hex_cb.hex_80.Thm_ExoticMean_Counterexample_not_EF_of_smallIndicators
public import Theorems.hex_0c.hex_97.Thm_ExoticMean_Counterexample_LocalControlData_smallIndicators

set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open Set Filter MeasureTheory
open scoped ENNReal NNReal Topology BigOperators
open ExoticMean ExoticMean.Counterexample
attribute [local instance] ExoticMean.Counterexample._p2m_local_instance_df173129e1_47
open Periodization
namespace ExoticMean.Counterexample
theorem _root_.solution
    {m : LinftyPer →L[ℝ] ℝ} (D : LocalControlData m)
    (h1 : m one = 1) (hV : ∀ v ∈ vanishingOnDenseOpen, m v = 0) :
    (∀ t : ℝ, 0 ≤ t → D.system.T t = ContinuousLinearMap.id ℝ ℝ) ∧
    (∀ t : ℝ, 0 ≤ t → ‖D.system.Φ t‖ = t) ∧
    ¬ HasIntegralRepresentation D.system ∧
    ∀ F : YoungFunction, ¬ EFAdmissible D.system F := by
  have hsmall := D.smallIndicators h1 hV
  exact ⟨fun t _ => D.system_T t, D.kappa,
    not_integral_of_smallIndicators D.system D.system_T hsmall,
    not_EF_of_smallIndicators D.system hsmall⟩
end ExoticMean.Counterexample
