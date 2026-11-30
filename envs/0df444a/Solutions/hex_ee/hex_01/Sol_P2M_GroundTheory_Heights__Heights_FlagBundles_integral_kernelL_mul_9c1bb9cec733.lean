-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_FlagBundles_integral_kernelL_mul_9c1bb9cec733
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T04:41:56.670503+00:00
-- url     : https://prove2.me/submissions/1a888ee3-bd06-4eb7-96de-7ea0776d35e4

import Mathlib
import Definitions.hex_e4.hex_c9.Def_GroundTheory_HeightsAndTheta_Heights_FlagBundles_Statements
import Definitions.hex_aa.hex_02.Def_GroundTheory_HeightsAndTheta_Heights_FlagBundles_StatementsSphereLongitude
import Definitions.hex_5c.hex_db.Def_GroundTheory_HeightsAndTheta_Heights_FlagBundles_StatementsZonalReduction
import Definitions.hex_57.hex_ed.Def_GroundTheory_HeightsAndTheta_Heights_FlagBundles_PZonalHeightReduction
import Theorems.hex_d9.hex_66.Thm_P2M_GroundTheory_Heights__Heights_FlagBundles_continuous_spherePoint_13b5ab104894
import Theorems.hex_52.hex_e4.Thm_P2M_GroundTheory_Heights__Heights_FlagBundles_measurable_kernelL_ef5004428be6
import Theorems.hex_77.hex_8c.Thm_P2M_GroundTheory_Heights__Heights_FlagBundles_kernelL_spherePoint_nonpos_8f970e5309ee
import Theorems.hex_b4.hex_57.Thm_P2M_GroundTheory_Heights__Heights_FlagBundles_integral_longitude_bc5922aa7990
import Theorems.hex_1f.hex_a8.Thm_P2M_GroundTheory_Heights__Heights_FlagBundles_abs_zonalKernel_le_446df3212d82
import Theorems.hex_31.hex_a8.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_add
import Theorems.hex_44.hex_64.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_mkSection
import Theorems.hex_91.hex_33.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_neg
import Theorems.hex_13.hex_f9.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_sub
import Theorems.hex_69.hex_95.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_zero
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
theorem _root_.solution (hK : ZonalKernel.Statement) {c₁ : ℝ} (h₁ : c₁ ∈ Ioo (-1 : ℝ) 1)
    (φ₁ : ℝ) {h : ℝ → ℝ} (hh : Continuous h) :
    Integrable (fun q : ℝ × ℝ => kernelL ⟪spherePoint c₁ φ₁, spherePoint q.1 q.2⟫_ℝ * h q.1)
        heightLongitudeMeasure ∧
      ∫ q, kernelL ⟪spherePoint c₁ φ₁, spherePoint q.1 q.2⟫_ℝ * h q.1 ∂heightLongitudeMeasure =
        ∫ c₂ in Icc (-1 : ℝ) 1, 2 * Real.pi * zonalKernel c₁ c₂ * h c₂ := by
  have h₁' : c₁ ∈ Icc (-1 : ℝ) 1 := Ioo_subset_Icc_self h₁
  have hne : ∀ᵐ x ∂(volume : Measure ℝ), x ≠ c₁ := compl_mem_ae_iff.mpr (measure_singleton c₁)
  have hae : ∀ᵐ c₂ ∂(volume.restrict (Icc (-1 : ℝ) 1)), c₂ ∈ Icc (-1 : ℝ) 1 ∧ c₂ ≠ c₁ := by
    filter_upwards [ae_restrict_mem measurableSet_Icc, ae_restrict_of_ae hne] with c₂ h h'
    exact ⟨h, h'⟩
  obtain ⟨M, hM⟩ := (isCompact_Icc : IsCompact (Icc (-1 : ℝ) 1)).exists_bound_of_continuousOn
    hh.continuousOn
  have hmeas : Measurable
      (fun q : ℝ × ℝ => kernelL ⟪spherePoint c₁ φ₁, spherePoint q.1 q.2⟫_ℝ * h q.1) :=
    (measurable_kernelL.comp
      ((continuous_const.inner continuous_spherePoint).measurable)).mul
      (hh.measurable.comp measurable_fst)
  have hint : Integrable
      (fun q : ℝ × ℝ => kernelL ⟪spherePoint c₁ φ₁, spherePoint q.1 q.2⟫_ℝ * h q.1)
      heightLongitudeMeasure := by
    rw [heightLongitudeMeasure, integrable_prod_iff hmeas.aestronglyMeasurable]
    refine ⟨?_, ?_⟩
    · filter_upwards [hae] with c₂ hc₂
      exact (integral_longitude hK h₁' hc₂.1 hc₂.2.symm φ₁).1.mul_const (h c₂)
    · refine Integrable.mono'
        (integrable_const (2 * Real.pi * (-(1 / 2) * Real.log ((1 - c₁ ^ 2) / 4)) * M))
        hmeas.aestronglyMeasurable.norm.integral_prod_right' ?_
      filter_upwards [hae] with c₂ hc₂
      have hl := (integral_longitude hK h₁' hc₂.1 hc₂.2.symm φ₁).2
      have hnp := kernelL_spherePoint_nonpos h₁' hc₂.1 φ₁
      have e : ∫ φ₂ in Ioc 0 (2 * Real.pi),
          ‖kernelL ⟪spherePoint c₁ φ₁, spherePoint (c₂, φ₂).1 (c₂, φ₂).2⟫_ℝ * h (c₂, φ₂).1‖ =
          -(2 * Real.pi * zonalKernel c₁ c₂) * |h c₂| := by
        rw [← hl, ← integral_neg, ← integral_mul_const]
        refine integral_congr_ae (Filter.Eventually.of_forall fun φ₂ => ?_)
        simp only [norm_mul, Real.norm_eq_abs, abs_of_nonpos (hnp φ₂)]
      rw [e]
      have hz := abs_zonalKernel_le h₁ hc₂.1
      have hM' : |h c₂| ≤ M := by simpa [Real.norm_eq_abs] using hM c₂ hc₂.1
      have hz' : -(2 * Real.pi * zonalKernel c₁ c₂) ≤
          2 * Real.pi * (-(1 / 2) * Real.log ((1 - c₁ ^ 2) / 4)) := by
        have := neg_abs_le (zonalKernel c₁ c₂)
        nlinarith [Real.pi_pos]
      have h0 : 0 ≤ -(2 * Real.pi * zonalKernel c₁ c₂) := by
        rw [← hl]
        exact neg_nonneg.mpr (setIntegral_nonpos measurableSet_Ioc fun φ₂ _ => hnp φ₂)
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg h0 (abs_nonneg _))]
      exact mul_le_mul hz' hM' (abs_nonneg _) (h0.trans hz')
  refine ⟨hint, ?_⟩
  rw [heightLongitudeMeasure, integral_prod _ hint]
  refine integral_congr_ae ?_
  filter_upwards [hae] with c₂ hc₂
  rw [integral_mul_const, (integral_longitude hK h₁' hc₂.1 hc₂.2.symm φ₁).2]
end GroundTheory.Heights₂.Heights.FlagBundles
