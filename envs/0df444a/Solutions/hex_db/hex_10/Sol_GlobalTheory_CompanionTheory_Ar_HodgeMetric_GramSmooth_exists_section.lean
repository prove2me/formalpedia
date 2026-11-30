-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.HodgeMetric.GramSmooth.exists_section
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T15:04:27.073309+00:00
-- url     : https://prove2.me/submissions/14fa0919-5ce2-4f04-8b03-83ef6b2c5d51

import Mathlib
import Definitions.hex_c3.hex_bf.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ContDiffUncentre
import Definitions.hex_d5.hex_33.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_CasimirCoefficients_CasChainA
import Definitions.hex_8f.hex_8f.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_PeriodGramSmoothPunctured
import Theorems.hex_2d.hex_14.Thm_GlobalTheory_AugCot_baseChangeAug_tmul
import Theorems.hex_c3.hex_22.Thm_GlobalTheory_AugCot_baseChangeEquiv_tmul_d
import Theorems.hex_7d.hex_50.Thm_GlobalTheory_AugCot_mvPolynomialBasis_apply
import Theorems.hex_a9.hex_88.Thm_GlobalTheory_CompanionTheory_Ar_HodgeMetric_isOpen_punct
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
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.HodgeMetric GlobalTheory.CompanionTheory.Ar.HodgeMetric.GramSmooth
open Matrix Filter Topology GroundTheory.Heights₂.Heights.Regular
open scoped ContDiff
variable {g : ℕ}
namespace GlobalTheory.CompanionTheory.Ar.HodgeMetric.GramSmooth
theorem _root_.solution {n a : ℕ} (h : a ≤ n) {u₀ : Fin n → ℂ} (hu : u₀ ∈ Flat.punct n a 1) :
    ∃ σ : (Fin n → ℂ) → Fin n → ℂ, ContDiffAt ℝ ∞ σ u₀ ∧
      ∀ᶠ u in 𝓝 u₀, σ u ∈ logCover h ∧ expCover a (σ u) = u := by
  classical
  have hne : ∀ k : Fin n, k.val < a → u₀ k ≠ 0 := hu.2
  refine ⟨fun u k => if k.val < a then Complex.log (u k / u₀ k) + Complex.log (u₀ k) else u k, ?_, ?_⟩
  · refine contDiffAt_pi.2 fun k => ?_
    by_cases hk : k.val < a
    · simp only [if_pos hk]
      have hs : u₀ k / u₀ k ∈ Complex.slitPlane := by
        rw [div_self (hne k hk)]; exact Complex.one_mem_slitPlane
      have hq : ContDiffAt ℝ ∞ (fun u : Fin n → ℂ => u k / u₀ k) u₀ :=
        ((contDiff_apply ℝ ℂ k).div_const _).contDiffAt
      exact (((Complex.contDiffAt_log hs).restrict_scalars ℝ).comp u₀ hq).add contDiffAt_const
    · simp only [if_neg hk]
      exact (contDiff_apply ℝ ℂ k).contDiffAt
  · have hP : ∀ᶠ u in 𝓝 u₀, u ∈ Flat.punct n a 1 := (isOpen_punct n a 1).mem_nhds hu
    have hS : ∀ᶠ u in 𝓝 u₀, ∀ k : Fin n, k.val < a → u k / u₀ k ∈ Complex.slitPlane := by
      refine eventually_all.2 fun k => ?_
      by_cases hk : k.val < a
      · have hc : ContinuousAt (fun u : Fin n → ℂ => u k / u₀ k) u₀ :=
          (continuous_apply k).continuousAt.div_const _
        have hs : u₀ k / u₀ k ∈ Complex.slitPlane := by
          rw [div_self (hne k hk)]; exact Complex.one_mem_slitPlane
        filter_upwards [hc.eventually_mem (Complex.isOpen_slitPlane.mem_nhds hs)] with u hu' _ using hu'
      · exact Eventually.of_forall fun u hk' => absurd hk' hk
    filter_upwards [hP, hS] with u hu' hs
    have hlt : ∀ k : Fin n, ‖u k‖ < 1 := fun k =>
      (norm_le_pi_norm u k).trans_lt (mem_ball_zero_iff.1 hu'.1)
    have hexp : ∀ k : Fin n, k.val < a →
        Complex.exp (Complex.log (u k / u₀ k) + Complex.log (u₀ k)) = u k := fun k hk => by
      rw [Complex.exp_add, Complex.exp_log (div_ne_zero (hu'.2 k hk) (hne k hk)), Complex.exp_log (hne k hk),
        div_mul_cancel₀ _ (hne k hk)]
    refine ⟨⟨fun i => ?_, fun k hk => ?_⟩, ?_⟩
    · have hi : (Fin.castLE h i).val < a := i.2
      simp only [if_pos hi]
      by_contra hc
      have h1 := hlt (Fin.castLE h i)
      rw [← hexp _ hi, Complex.norm_exp] at h1
      exact absurd (Real.one_le_exp (not_lt.1 hc)) (not_le.2 h1)
    · simp only [if_neg (not_lt.2 hk)]
      exact hlt k
    · funext k
      by_cases hk : k.val < a
      · simp only [expCover, if_pos hk]
        exact hexp k hk
      · simp only [expCover, if_neg hk]
end GlobalTheory.CompanionTheory.Ar.HodgeMetric.GramSmooth
