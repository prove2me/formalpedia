-- Prove2me | solution 1 for AnalyticReference.An.H.tame_of_smooth
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T15:43:47.882068+00:00
-- url     : https://prove2.me/submissions/335bed8c-5fb2-4e95-8a90-bd9d67c40aa7

import Definitions.hex_f1.hex_23.Def_Development_WeilBound_CoreStatements_CentralCharts_PshAt0
import Definitions.hex_55.hex_a3.Def_Development_WeilBound_CoreStatements_CentralCharts_ContDiffAtLogNorm
import Theorems.hex_8b.hex_77.Thm_AnalyticReference_An_H_one_le_logR
import Theorems.hex_42.hex_74.Thm_AnalyticReference_An_H_one_le_log_logR
import Theorems.hex_b5.hex_f7.Thm_AnalyticReference_An_H_tame_of
import Theorems.hex_2d.hex_14.Thm_GlobalTheory_AugCot_baseChangeAug_tmul
import Theorems.hex_c3.hex_22.Thm_GlobalTheory_AugCot_baseChangeEquiv_tmul_d
import Theorems.hex_7d.hex_50.Thm_GlobalTheory_AugCot_mvPolynomialBasis_apply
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
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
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
theorem _root_.solution (a : ℕ) (hf : ∀ᶠ t in 𝓝 (0 : Fin n → ℂ), ContDiffAt ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) f t) :
    Tame a f := by
  have h0 : ContDiffAt ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) f 0 := hf.self_of_nhds
  have hc1 : ContinuousAt f 0 := h0.continuousAt
  have hc2 : ContinuousAt (fderiv ℝ f) 0 := (h0.fderiv_right (m := 0) (by simp)).continuousAt
  have e1 : ∀ᶠ t in 𝓝 (0 : Fin n → ℂ), |f t| < |f 0| + 1 :=
    (continuous_abs.continuousAt.comp hc1).eventually (gt_mem_nhds (lt_add_one _))
  have e2 : ∀ᶠ t in 𝓝 (0 : Fin n → ℂ), ‖fderiv ℝ f t‖ < ‖fderiv ℝ f 0‖ + 1 :=
    hc2.norm.eventually (gt_mem_nhds (lt_add_one _))
  obtain ⟨δ, hδ, hδh⟩ := Metric.eventually_nhds_iff.mp (hf.and (e1.and e2))
  have hM0 : 0 ≤ max (|f 0| + 1) (‖fderiv ℝ f 0‖ + 1) := le_max_of_le_left (by positivity)
  apply tame_of (ε := δ) (C₁ := max (|f 0| + 1) (‖fderiv ℝ f 0‖ + 1)) (C₂ := max (|f 0| + 1) (‖fderiv ℝ f 0‖ + 1))
    (e := max (|f 0| + 1) (‖fderiv ℝ f 0‖ + 1)) hδ hM0 hM0 hM0
  intro t ht ht1 hoff
  obtain ⟨hct, hb1, hb2⟩ := hδh (by rwa [dist_zero_right])
  have hL := one_le_logR ht1 hoff
  have hLL := one_le_log_logR ht1 hoff
  refine ⟨hct, ?_, ?_⟩
  · have : |f t| ≤ max (|f 0| + 1) (‖fderiv ℝ f 0‖ + 1) := hb1.le.trans (le_max_left _ _)
    nlinarith
  · have hb : ‖fderiv ℝ f t‖ ≤ max (|f 0| + 1) (‖fderiv ℝ f 0‖ + 1) := hb2.le.trans (le_max_right _ _)
    have hp : 1 ≤ logR a t ^ max (|f 0| + 1) (‖fderiv ℝ f 0‖ + 1) := Real.one_le_rpow hL hM0
    have he : 1 ≤ Real.exp (logR a t / 2) := Real.one_le_exp (by linarith)
    have h1 : 1 ≤ logR a t ^ max (|f 0| + 1) (‖fderiv ℝ f 0‖ + 1) * Real.exp (logR a t / 2) := by nlinarith
    calc ‖fderiv ℝ f t‖ ≤ max (|f 0| + 1) (‖fderiv ℝ f 0‖ + 1) := hb
      _ ≤ max (|f 0| + 1) (‖fderiv ℝ f 0‖ + 1) * (logR a t ^ max (|f 0| + 1) (‖fderiv ℝ f 0‖ + 1) * Real.exp (logR a t / 2)) :=
        le_mul_of_one_le_right hM0 h1
      _ = _ := by ring
end AnalyticReference.An.H
