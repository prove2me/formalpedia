-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_FlagBundles_ZonalHeightReduction_proof_4e49654aa5ed
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T04:56:42.183003+00:00
-- url     : https://prove2.me/submissions/29a306d7-586f-4a9e-9abf-c54dfc797f3e

import Mathlib
import Definitions.hex_e4.hex_c9.Def_GroundTheory_HeightsAndTheta_Heights_FlagBundles_Statements
import Definitions.hex_aa.hex_02.Def_GroundTheory_HeightsAndTheta_Heights_FlagBundles_StatementsSphereLongitude
import Definitions.hex_5c.hex_db.Def_GroundTheory_HeightsAndTheta_Heights_FlagBundles_StatementsZonalReduction
import Definitions.hex_57.hex_ed.Def_GroundTheory_HeightsAndTheta_Heights_FlagBundles_PZonalHeightReduction
import Theorems.hex_db.hex_a5.Thm_P2M_GroundTheory_Heights__Heights_FlagBundles_spherePoint_two_7da085703dba
import Theorems.hex_d9.hex_66.Thm_P2M_GroundTheory_Heights__Heights_FlagBundles_continuous_spherePoint_13b5ab104894
import Theorems.hex_52.hex_e4.Thm_P2M_GroundTheory_Heights__Heights_FlagBundles_measurable_kernelL_ef5004428be6
import Theorems.hex_77.hex_8c.Thm_P2M_GroundTheory_Heights__Heights_FlagBundles_kernelL_spherePoint_nonpos_8f970e5309ee
import Theorems.hex_1f.hex_a8.Thm_P2M_GroundTheory_Heights__Heights_FlagBundles_abs_zonalKernel_le_446df3212d82
import Theorems.hex_94.hex_22.Thm_P2M_GroundTheory_Heights__Heights_FlagBundles_integrableOn_log_one_sub_sq_befcd81db5e9
import Theorems.hex_ee.hex_01.Thm_P2M_GroundTheory_Heights__Heights_FlagBundles_integral_kernelL_mul_9c1bb9cec733
import Theorems.hex_31.hex_a8.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_add
import Theorems.hex_44.hex_64.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_mkSection
import Theorems.hex_91.hex_33.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_neg
import Theorems.hex_13.hex_f9.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_sub
import Theorems.hex_69.hex_95.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_zero
import Theorems.hex_91.hex_58.Thm_P2M_GroundTheory_Heights__Heights_FlagBundles_sphereMeasure_univ_501d0f2b3793
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_add
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_mkSection
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_neg
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_sub
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_zero



set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.FlagBundles
open MeasureTheory Set
open scoped InnerProductSpace
noncomputable section
namespace GroundTheory.Heights₂.Heights.FlagBundles
namespace ZonalHeightReduction
theorem _root_.solution (hA : SphereLongitudeCoordinates.Statement)
    (hK : ZonalKernel.Statement) : ZonalHeightReduction.Statement := by
  intro F H
  have : IsProbabilityMeasure sphereMeasure := ⟨sphereMeasure_univ⟩
  set μ := heightLongitudeMeasure with hμ
  have hsp : Measurable (fun q : ℝ × ℝ => spherePoint q.1 q.2) :=
    continuous_spherePoint.measurable
  have hι : Measurable (fun n : Sphere2 => (n : E3)) := measurable_subtype_coe
  set k : ENNReal := (ENNReal.ofReal (4 * Real.pi))⁻¹ with hk
  have hA' : sphereMeasure.map (fun n : Sphere2 => (n : E3)) =
      k • μ.map (fun q : ℝ × ℝ => spherePoint q.1 q.2) := by
    rw [hA, hμ, heightLongitudeMeasure, Measure.prod_restrict, ← Measure.volume_eq_prod]
  have hmap : pairMeasure.map (Prod.map (fun n : Sphere2 => (n : E3)) (fun n : Sphere2 => (n : E3))) =
      (k * k) • (μ.prod μ).map
        (Prod.map (fun q : ℝ × ℝ => spherePoint q.1 q.2) (fun q : ℝ × ℝ => spherePoint q.1 q.2)) := by
    rw [pairMeasure, ← Measure.map_prod_map _ _ hι hι, hA', Measure.prod_smul_left,
      Measure.prod_smul_right, Measure.map_prod_map _ _ hsp hsp, smul_smul]
  have h4 : ENNReal.ofReal (4 * Real.pi) ≠ 0 := (ENNReal.ofReal_pos.mpr (by positivity)).ne'
  have hk0 : k * k ≠ 0 :=
    mul_ne_zero (ENNReal.inv_ne_zero.mpr ENNReal.ofReal_ne_top)
      (ENNReal.inv_ne_zero.mpr ENNReal.ofReal_ne_top)
  have hktop : k * k ≠ ⊤ := ENNReal.mul_ne_top (ENNReal.inv_ne_top.mpr h4) (ENNReal.inv_ne_top.mpr h4)
  set g : E3 × E3 → ℝ := fun x => kernelL ⟪x.1, x.2⟫_ℝ * F.eval (x.1 2) * H.eval (x.2 2) with hg
  have hgm : Measurable g := by
    have hF : Continuous (fun x : E3 × E3 => F.eval (x.1 2)) := by fun_prop
    have hH : Continuous (fun x : E3 × E3 => H.eval (x.2 2)) := by fun_prop
    exact ((measurable_kernelL.comp continuous_inner.measurable).mul hF.measurable).mul hH.measurable
  set ψ : (ℝ × ℝ) × (ℝ × ℝ) → ℝ := fun q =>
    kernelL ⟪spherePoint q.1.1 q.1.2, spherePoint q.2.1 q.2.2⟫_ℝ * F.eval q.1.1 * H.eval q.2.1
    with hψdef
  have hgψ : g ∘ Prod.map (fun q : ℝ × ℝ => spherePoint q.1 q.2)
      (fun q : ℝ × ℝ => spherePoint q.1 q.2) = ψ := by
    funext q
    simp [hg, hψdef, spherePoint_two]
  have hψm : Measurable ψ := hgψ ▸ hgm.comp (hsp.prodMap hsp)
  have haeI : ∀ᵐ c ∂(volume.restrict (Icc (-1 : ℝ) 1)), c ∈ Ioo (-1 : ℝ) 1 :=
    ae_restrict_of_ae_eq_of_ae_restrict Ioo_ae_eq_Icc (ae_restrict_mem measurableSet_Ioo)
  have hae₁ : ∀ᵐ q ∂μ, q.1 ∈ Ioo (-1 : ℝ) 1 := Measure.quasiMeasurePreserving_fst.ae haeI
  have hae₂ : ∀ᵐ q ∂μ, q.1 ∈ Icc (-1 : ℝ) 1 :=
    Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Icc)
  obtain ⟨MF, hMF⟩ := (isCompact_Icc : IsCompact (Icc (-1 : ℝ) 1)).exists_bound_of_continuousOn
    F.continuous.continuousOn
  obtain ⟨MH, hMH⟩ := (isCompact_Icc : IsCompact (Icc (-1 : ℝ) 1)).exists_bound_of_continuousOn
    H.continuous.continuousOn
  have hslice : ∀ q₁ : ℝ × ℝ, (fun q₂ => ψ (q₁, q₂)) = fun q₂ : ℝ × ℝ =>
      kernelL ⟪spherePoint q₁.1 q₁.2, spherePoint q₂.1 q₂.2⟫_ℝ * (F.eval q₁.1 * H.eval q₂.1) := by
    intro q₁
    funext q₂
    simp only [hψdef]
    ring
  have hψint : Integrable ψ (μ.prod μ) := by
    rw [integrable_prod_iff hψm.aestronglyMeasurable]
    refine ⟨?_, ?_⟩
    · filter_upwards [hae₁] with q₁ hq₁
      rw [hslice q₁]
      exact (integral_kernelL_mul hK hq₁ q₁.2 (h := fun c₂ => F.eval q₁.1 * H.eval c₂)
        (by fun_prop)).1
    · have hw := (((((integrableOn_log_one_sub_sq.comp_fst
        (volume.restrict (Ioc 0 (2 * Real.pi)))).const_mul (-(1 / 2))).const_mul
        (2 * Real.pi)).mul_const (MF * MH)).mul_const 2)
      refine Integrable.mono' hw hψm.aestronglyMeasurable.norm.integral_prod_right' ?_
      filter_upwards [hae₁] with q₁ hq₁
      have hq₁' := Ioo_subset_Icc_self hq₁
      have e : ∫ q₂, ‖ψ (q₁, q₂)‖ ∂μ = ∫ q₂, kernelL ⟪spherePoint q₁.1 q₁.2,
          spherePoint q₂.1 q₂.2⟫_ℝ * (-(|F.eval q₁.1| * |H.eval q₂.1|)) ∂μ := by
        refine integral_congr_ae ?_
        filter_upwards [hae₂] with q₂ hq₂
        have := kernelL_spherePoint_nonpos hq₁' hq₂ q₁.2 q₂.2
        simp only [hψdef, norm_mul, Real.norm_eq_abs, abs_of_nonpos this]
        ring
      rw [e, (integral_kernelL_mul hK hq₁ q₁.2 (h := fun c₂ => -(|F.eval q₁.1| * |H.eval c₂|))
        (by fun_prop)).2]
      refine (norm_setIntegral_le_of_norm_le_const_ae'
        (C := 2 * Real.pi * (-(1 / 2) * Real.log ((1 - q₁.1 ^ 2) / 4)) * (MF * MH))
        measure_Icc_lt_top (Filter.Eventually.of_forall fun c₂ hc₂ => ?_)).trans (le_of_eq ?_)
      · have hz := abs_zonalKernel_le hq₁ hc₂
        have hF : |F.eval q₁.1| ≤ MF := by simpa [Real.norm_eq_abs] using hMF q₁.1 hq₁'
        have hH : |H.eval c₂| ≤ MH := by simpa [Real.norm_eq_abs] using hMH c₂ hc₂
        simp only [norm_mul, norm_neg, Real.norm_eq_abs, abs_abs, abs_of_pos Real.pi_pos,
          abs_two]
        have hw0 : 0 ≤ -(1 / 2) * Real.log ((1 - q₁.1 ^ 2) / 4) := (abs_nonneg _).trans hz
        exact mul_le_mul (mul_le_mul_of_nonneg_left hz (by positivity))
          (mul_le_mul hF hH (abs_nonneg _) ((abs_nonneg _).trans hF)) (by positivity)
          (by positivity)
      · simp [measureReal_def, Real.volume_Icc]
        norm_num
  have hψval : ∫ q, ψ q ∂(μ.prod μ) = 4 * Real.pi ^ 2 *
      ∫ c₁ in (-1 : ℝ)..1, ∫ c₂ in (-1 : ℝ)..1, zonalKernel c₁ c₂ * F.eval c₁ * H.eval c₂ := by
    rw [integral_prod ψ hψint]
    have e : ∀ᵐ q₁ ∂μ, ∫ q₂, ψ (q₁, q₂) ∂μ = (fun c₁ => 2 * Real.pi *
        ∫ c₂ in (-1 : ℝ)..1, zonalKernel c₁ c₂ * F.eval c₁ * H.eval c₂) q₁.1 := by
      filter_upwards [hae₁] with q₁ hq₁
      rw [hslice q₁, (integral_kernelL_mul hK hq₁ q₁.2 (h := fun c₂ => F.eval q₁.1 * H.eval c₂)
        (by fun_prop)).2, integral_Icc_eq_integral_Ioc,
        ← intervalIntegral.integral_of_le (by norm_num), ← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun c₂ _ => ?_
      ring
    rw [integral_congr_ae e, hμ, heightLongitudeMeasure, integral_fun_fst (fun c₁ : ℝ => 2 * Real.pi *
        ∫ c₂ in (-1 : ℝ)..1, zonalKernel c₁ c₂ * F.eval c₁ * H.eval c₂),
      integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by norm_num),
      intervalIntegral.integral_const_mul]
    simp [measureReal_def, Real.volume_Ioc, ENNReal.toReal_ofReal, Real.pi_pos.le]
    ring
  have hf : (fun p : Sphere2 × Sphere2 => kernelL ⟪(p.1 : E3), (p.2 : E3)⟫_ℝ *
      F.eval (height p.1) * H.eval (height p.2)) =
      g ∘ Prod.map (fun n : Sphere2 => (n : E3)) (fun n : Sphere2 => (n : E3)) := rfl
  have hT := hsp.prodMap hsp
  have hI := hι.prodMap hι
  rw [hf]
  constructor
  · rw [← integrable_map_measure hgm.aestronglyMeasurable hI.aemeasurable, hmap,
      integrable_smul_measure hk0 hktop,
      integrable_map_measure hgm.aestronglyMeasurable hT.aemeasurable, hgψ]
    exact hψint
  · calc ∫ p, (g ∘ Prod.map (fun n : Sphere2 => (n : E3)) (fun n : Sphere2 => (n : E3))) p
          ∂pairMeasure
        = ∫ x, g x ∂(pairMeasure.map
            (Prod.map (fun n : Sphere2 => (n : E3)) (fun n : Sphere2 => (n : E3)))) :=
          (integral_map hI.aemeasurable hgm.aestronglyMeasurable).symm
      _ = (k * k).toReal • ∫ q, (g ∘ Prod.map (fun q : ℝ × ℝ => spherePoint q.1 q.2)
            (fun q : ℝ × ℝ => spherePoint q.1 q.2)) q ∂(μ.prod μ) := by
          rw [hmap, integral_smul_measure, integral_map hT.aemeasurable hgm.aestronglyMeasurable]
          rfl
      _ = (k * k).toReal • ∫ q, ψ q ∂(μ.prod μ) := by rw [hgψ]
      _ = _ := by
          rw [hψval, hk, ENNReal.toReal_mul, ENNReal.toReal_inv,
            ENNReal.toReal_ofReal (by positivity), smul_eq_mul]
          field_simp
end ZonalHeightReduction
end GroundTheory.Heights₂.Heights.FlagBundles
