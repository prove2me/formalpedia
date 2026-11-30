-- Prove2me | solution 1 for Auto.RawStability.aux_endpointLpCMLM_congr_ae
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T02:16:56.490135+00:00
-- url     : https://prove2.me/submissions/29ee6ff4-8893-4e74-abe0-019ceb6f351f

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
    {n J : ℕ} (p q : Fin n → ENNReal)
    [∀ i, Fact (1 ≤ p i)] [∀ i, Fact (1 ≤ q i)]
    (hp_top : ∀ i, p i ≠ ∞) (hq_top : ∀ i, q i ≠ ∞)
    (hpsum : ∑ i, (p i)⁻¹ = (2 : ENNReal)⁻¹)
    (hqsum : ∑ i, (q i)⁻¹ = (2 : ENNReal)⁻¹)
    (t : Fin (J + 1) → ℝ) (htpos : ∀ k, 0 < t k)
    (f : ∀ i, Lp ℂ (p i) (volume : Measure (rteRealVector n)))
    (g : ∀ i, Lp ℂ (q i) (volume : Measure (rteRealVector n)))
    (hfg : ∀ i, (f i : rteRealVector n → ℂ) =ᵐ[volume] (g i : rteRealVector n → ℂ)) :
    ((aux_endpointLpCMLM p hp_top hpsum t htpos f :
      Lp ℂ 2 ((Measure.count : Measure (Fin J)).prod
        (volume : Measure (rteRealVector n)))) : Fin J × rteRealVector n → ℂ) =ᵐ[
        (Measure.count : Measure (Fin J)).prod (volume : Measure (rteRealVector n))]
      ((aux_endpointLpCMLM q hq_top hqsum t htpos g :
        Lp ℂ 2 ((Measure.count : Measure (Fin J)).prod
          (volume : Measure (rteRealVector n)))) : Fin J × rteRealVector n → ℂ) := by
  let R : Fin (J + 1) → rteRealVector n → ℂ := fun k x ↦
    complexTwistedAverageAtScale (t k) unitIntervalKernel (fun i y ↦ f i y) x
  let S : Fin (J + 1) → rteRealVector n → ℂ := fun k x ↦
    complexTwistedAverageAtScale (t k) unitIntervalKernel (fun i y ↦ g i y) x
  have hR (k : Fin (J + 1)) : R k =ᵐ[volume] S k := by
    dsimp [R, S, complexTwistedAverageAtScale]
    exact aux_complexTwistedAverage_congr_ae
      (scaleKernel (t k) unitIntervalKernel)
      (aux_scaleKernel_unitInterval_integrable (htpos k))
      (aux_scaleKernel_unitInterval_nonneg (htpos k))
      (fun i x ↦ f i x) (fun i x ↦ g i x) hfg
  have hdiff :
      (fun z : Fin J × rteRealVector n ↦ R z.1.succ z.2 - R z.1.castSucc z.2) =ᵐ[
        (Measure.count : Measure (Fin J)).prod (volume : Measure (rteRealVector n))]
      fun z ↦ S z.1.succ z.2 - S z.1.castSucc z.2 :=
    Auto.aux_packed_ae_eq_of_forall' (fun j ↦
      (hR j.succ).sub (hR j.castSucc))
  calc
    ((aux_endpointLpCMLM p hp_top hpsum t htpos f :
      Lp ℂ 2 ((Measure.count : Measure (Fin J)).prod
        (volume : Measure (rteRealVector n)))) : Fin J × rteRealVector n → ℂ) =ᵐ[
        (Measure.count : Measure (Fin J)).prod (volume : Measure (rteRealVector n))]
        (fun z ↦ R z.1.succ z.2 - R z.1.castSucc z.2) := by
      simpa [R] using aux_endpointLpCMLM_raw_ae p hp_top hpsum t htpos f
    _ =ᵐ[(Measure.count : Measure (Fin J)).prod (volume : Measure (rteRealVector n))]
        (fun z ↦ S z.1.succ z.2 - S z.1.castSucc z.2) := hdiff
    _ =ᵐ[(Measure.count : Measure (Fin J)).prod (volume : Measure (rteRealVector n))]
        ((aux_endpointLpCMLM q hq_top hqsum t htpos g :
          Lp ℂ 2 ((Measure.count : Measure (Fin J)).prod
            (volume : Measure (rteRealVector n)))) : Fin J × rteRealVector n → ℂ) := by
      simpa [S] using (aux_endpointLpCMLM_raw_ae q hq_top hqsum t htpos g).symm
end Auto.RawStability
