-- Prove2me | solution 1 for AnalyticReference.An.H.snd_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T15:13:04.403101+00:00
-- url     : https://prove2.me/submissions/8d497608-7f5b-4d21-b831-7f40b0274fec

import Definitions.hex_f1.hex_23.Def_Development_WeilBound_CoreStatements_CentralCharts_PshAt0
import Definitions.hex_55.hex_a3.Def_Development_WeilBound_CoreStatements_CentralCharts_ContDiffAtLogNorm
import Theorems.hex_2d.hex_14.Thm_GlobalTheory_AugCot_baseChangeAug_tmul
import Theorems.hex_c3.hex_22.Thm_GlobalTheory_AugCot_baseChangeEquiv_tmul_d
import Theorems.hex_7d.hex_50.Thm_GlobalTheory_AugCot_mvPolynomialBasis_apply
import Theorems.hex_de.hex_c4.Thm_GlobalTheory_CompanionTheory_Ar_PB_VertClose_symm
import Theorems.hex_ed.hex_9a.Thm_GlobalTheory_EigenSplit_coe_eigenBaseChangeEquiv_tmul
import Theorems.hex_94.hex_66.Thm_GlobalTheory_PDivGroup_muLieGen_dlogT
import Theorems.hex_24.hex_51.Thm_GlobalTheory_PDiv_digit_zero
import Theorems.hex_af.hex_03.Thm_GlobalTheory_PDiv_muChar_muT
import Theorems.hex_31.hex_a8.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_add
import Theorems.hex_44.hex_64.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_mkSection
import Theorems.hex_91.hex_33.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_neg
import Theorems.hex_13.hex_f9.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_sub
import Theorems.hex_69.hex_95.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_zero
import Theorems.hex_b1.hex_db.Thm_P2M_GroundTheory_Heights__Heights_CP_liftCLM_apply_9967eb0e0ab3
import Theorems.hex_c8.hex_1a.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_one_661faae583ac
import Theorems.hex_51.hex_30.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_zero_4f3b615e7508
import Theorems.hex_46.hex_2d.Thm_ReciprocityTheory_AnForm_M_ima_apply
import Theorems.hex_6b.hex_e7.Thm_ReciprocityTheory_AnForm_M_rea_apply
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.AugCot.baseChangeAug_tmul
attribute [local simp] GlobalTheory.AugCot.baseChangeEquiv_tmul_d
attribute [local simp] GlobalTheory.AugCot.mvPolynomialBasis_apply
attribute [local simp] GlobalTheory.EigenSplit.coe_eigenBaseChangeEquiv_tmul
attribute [local simp] GlobalTheory.PDiv.digit_zero
attribute [local simp] GlobalTheory.PDiv.muChar_muT
attribute [local simp] GlobalTheory.PDivGroup.muLieGen_dlogT
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_add
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_mkSection
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_neg
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_sub
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_zero
attribute [local simp] P2M_GroundTheory_Heights__Heights_CP_liftCLM_apply_9967eb0e0ab3
attribute [local simp] P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_one_661faae583ac
attribute [local simp] P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_zero_4f3b615e7508
attribute [local simp] ReciprocityTheory.AnForm.M.ima_apply
attribute [local simp] ReciprocityTheory.AnForm.M.rea_apply



set_option autoImplicit false
noncomputable section
open AnalyticReference AnalyticReference.An AnalyticReference.An.H
open ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M GlobalTheory.CompanionTheory.Ar Filter Topology
variable {n a : ℕ} {f g : (Fin n → ℂ) → ℝ}
namespace AnalyticReference.An.H
theorem _root_.solution (hf : ContDiffAt ℝ 2 f 0) (hm : IsLocalMin f 0) (v : Fin n → ℂ) :
    0 ≤ fderiv ℝ (fderiv ℝ f) 0 v v := by
  set ψ := fderiv ℝ f with hψe
  set B := fderiv ℝ ψ 0 with hB
  have hψd : DifferentiableAt ℝ ψ 0 := (hf.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have hψ0 : ψ 0 = 0 := hm.fderiv_eq_zero
  by_contra hq
  push_neg at hq
  set q := B v v with hqe
  set η := -q / (2 * (‖v‖ ^ 2 + 1)) with hη
  have hηpos : 0 < η := div_pos (by linarith) (by positivity)
  have ho := hasFDerivAt_iff_isLittleO_nhds_zero.mp hψd.hasFDerivAt
  have e1 : ∀ᶠ h in 𝓝 (0 : Fin n → ℂ), ‖ψ (0 + h) - ψ 0 - B h‖ ≤ η * ‖h‖ := ho.bound hηpos
  have e2 : ∀ᶠ y in 𝓝 (0 : Fin n → ℂ), DifferentiableAt ℝ f y :=
    (hf.eventually (by simp)).mono fun y hy => hy.differentiableAt (by norm_num)
  have e3 : ∀ᶠ y in 𝓝 (0 : Fin n → ℂ), f 0 ≤ f y := hm
  obtain ⟨δ, hδ, hδh⟩ := Metric.eventually_nhds_iff.mp (e1.and (e2.and e3))
  set s := δ / (2 * (‖v‖ + 1)) with hs
  have hspos : 0 < s := by positivity
  have hsv : ∀ ξ ∈ Set.Icc 0 s, dist (ξ • v) 0 < δ := by
    intro ξ hξ
    rw [dist_zero_right, norm_smul, Real.norm_eq_abs, abs_of_nonneg hξ.1]
    calc ξ * ‖v‖ ≤ s * ‖v‖ := mul_le_mul_of_nonneg_right hξ.2 (norm_nonneg _)
      _ < δ := by
        rw [hs, div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
        nlinarith [norm_nonneg v]
  have hderiv : ∀ ξ ∈ Set.Icc 0 s, HasDerivAt (fun ξ : ℝ => f (ξ • v)) (ψ (ξ • v) v) ξ := by
    intro ξ hξ
    have hd := (hδh (hsv ξ hξ)).2.1
    have := hd.hasFDerivAt.comp_hasDerivAt ξ ((hasDerivAt_id ξ).smul_const v)
    simp only [one_smul, id] at this
    exact this
  obtain ⟨c, hc, hcs⟩ := exists_hasDerivAt_eq_slope (fun ξ : ℝ => f (ξ • v)) (fun ξ => ψ (ξ • v) v) hspos
    (fun ξ hξ => (hderiv ξ hξ).continuousAt.continuousWithinAt)
    (fun ξ hξ => hderiv ξ (Set.Ioo_subset_Icc_self hξ))
  have hcI : c ∈ Set.Icc 0 s := Set.Ioo_subset_Icc_self hc
  have hb := (hδh (hsv c hcI)).1
  simp only [zero_add, hψ0, sub_zero] at hb
  have hfs := (hδh (hsv s ⟨hspos.le, le_rfl⟩)).2.2
  have hBc : B (c • v) v = c * q := by simp [map_smul, hqe]
  have hbound : ψ (c • v) v ≤ c * q / 2 := by
    have h1 : |(ψ (c • v) - B (c • v)) v| ≤ η * ‖c • v‖ * ‖v‖ := by
      calc |(ψ (c • v) - B (c • v)) v| = ‖(ψ (c • v) - B (c • v)) v‖ := (Real.norm_eq_abs _).symm
        _ ≤ ‖ψ (c • v) - B (c • v)‖ * ‖v‖ := ContinuousLinearMap.le_opNorm _ _
        _ ≤ η * ‖c • v‖ * ‖v‖ := mul_le_mul_of_nonneg_right hb (norm_nonneg _)
    have h2 : ‖c • v‖ = c * ‖v‖ := by rw [norm_smul, Real.norm_eq_abs, abs_of_pos hc.1]
    have h3 : (ψ (c • v) - B (c • v)) v = ψ (c • v) v - c * q := by
      rw [ContinuousLinearMap.sub_apply, hBc]
    rw [h3, h2] at h1
    have h4 : η * (c * ‖v‖) * ‖v‖ ≤ c * (-q / 2) := by
      have : η * ‖v‖ ^ 2 ≤ -q / 2 := by
        rw [hη, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
        nlinarith [sq_nonneg ‖v‖]
      nlinarith [hc.1]
    have := (abs_le.mp h1).2
    linarith
  have hneg : ψ (c • v) v < 0 := by nlinarith [hc.1]
  rw [hcs] at hneg
  simp only [zero_smul, sub_zero] at hneg
  rw [div_lt_iff₀ hspos, zero_mul] at hneg
  linarith
end AnalyticReference.An.H
