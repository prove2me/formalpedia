-- Prove2me | solution 1 for Auto.RawStability.aux_endpointLpCMLM_ae_eq_zero_of_component_ae_eq_zero
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T02:29:41.719029+00:00
-- url     : https://prove2.me/submissions/174be519-8f57-4410-ad81-b4438b1dc363

module
public import Definitions.hex_0a.hex_fb.Def_LeanNct_Defs
public import Definitions.hex_32.hex_77.Def_LeanNct_Auto_Reduction_TwistedAverages
public import Definitions.hex_3b.hex_3f.Def_LeanNct_Auto_Reduction_FinalReduction
public import Definitions.hex_90.hex_1e.Def_LeanNct_Auto_Reduction_VariationSeminorms
public import Definitions.hex_c1.hex_9f.Def_LeanNct_Auto_CalderonTransference
public import Definitions.hex_48.hex_21.Def_LeanNct_Auto_MultilinearInterpolation
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Analysis.LocallyConvex.Separation
public import Mathlib.Data.Fin.Tuple.Sort
public import Definitions.hex_a2.hex_9a.Def_LeanNct_Auto_RealToErgodic
public import Theorems.hex_74.hex_b9.Thm_Auto_RawStability_aux_complexTwistedAverage_ae_eq_zero_of_component_ae_eq_zero
public import Theorems.hex_36.hex_cc.Thm_Auto_RawStability_aux_endpointLpCMLM_raw_ae
public import Theorems.hex_76.hex_3c.Thm_Auto_aux_packLpCMLM_apply
public import Theorems.hex_8e.hex_bd.Thm_P2M_Auto_aux_packed_ae_eq_of_forall__7c7223ae472a
attribute [local simp] Auto.aux_packLpCMLM_apply



set_option autoImplicit true
@[expose] public section
public section
open Auto
universe u
open MeasureTheory Set
open scoped BigOperators ENNReal
noncomputable section
open Auto.RawStability
namespace Auto.RawStability
theorem _root_.solution
    {n J : ℕ} (p : Fin n → ENNReal) [∀ i, Fact (1 ≤ p i)]
    (hp_top : ∀ i, p i ≠ ∞)
    (hsum : ∑ i, (p i)⁻¹ = (2 : ENNReal)⁻¹)
    (t : Fin (J + 1) → ℝ) (htpos : ∀ k, 0 < t k)
    (m : ∀ i, Lp ℂ (p i) (volume : Measure (rteRealVector n)))
    (i : Fin n) (hmi : (m i : rteRealVector n → ℂ) =ᵐ[volume] 0) :
    ((aux_endpointLpCMLM p hp_top hsum t htpos m :
      Lp ℂ 2 ((Measure.count : Measure (Fin J)).prod
        (volume : Measure (rteRealVector n)))) : Fin J × rteRealVector n → ℂ) =ᵐ[
        (Measure.count : Measure (Fin J)).prod (volume : Measure (rteRealVector n))] 0 := by
  let R : Fin (J + 1) → rteRealVector n → ℂ := fun k x ↦
    complexTwistedAverageAtScale (t k) unitIntervalKernel (fun j y ↦ m j y) x
  have hRzero (k : Fin (J + 1)) : R k =ᵐ[volume] 0 := by
    dsimp [R, complexTwistedAverageAtScale]
    exact aux_complexTwistedAverage_ae_eq_zero_of_component_ae_eq_zero
      (scaleKernel (t k) unitIntervalKernel)
      (aux_scaleKernel_unitInterval_integrable (htpos k))
      (aux_scaleKernel_unitInterval_nonneg (htpos k))
      (fun j y ↦ m j y) i hmi
  have hdiffzero :
      (fun z : Fin J × rteRealVector n ↦ R z.1.succ z.2 - R z.1.castSucc z.2) =ᵐ[
        (Measure.count : Measure (Fin J)).prod (volume : Measure (rteRealVector n))]
        (0 : Fin J × rteRealVector n → ℂ) := by
    refine Auto.aux_packed_ae_eq_of_forall'
      (f := fun j x ↦ R j.succ x - R j.castSucc x)
      (g := fun _ _ ↦ 0) ?_
    intro j
    filter_upwards [hRzero j.succ, hRzero j.castSucc] with x hsucc hpred
    simp [hsucc, hpred]
  calc
    ((aux_endpointLpCMLM p hp_top hsum t htpos m :
      Lp ℂ 2 ((Measure.count : Measure (Fin J)).prod
        (volume : Measure (rteRealVector n)))) : Fin J × rteRealVector n → ℂ) =ᵐ[
        (Measure.count : Measure (Fin J)).prod (volume : Measure (rteRealVector n))]
        (fun z ↦ R z.1.succ z.2 - R z.1.castSucc z.2) := by
      simpa [R] using aux_endpointLpCMLM_raw_ae p hp_top hsum t htpos m
    _ =ᵐ[(Measure.count : Measure (Fin J)).prod (volume : Measure (rteRealVector n))] 0 :=
      hdiffzero
end Auto.RawStability
