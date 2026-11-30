-- Prove2me | solution 1 for RootFieldNumerics.Desc.analytic_off
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T15:22:18.815167+00:00
-- url     : https://prove2.me/submissions/b1a355c3-231b-4041-bb61-a1dfc263af3d

import Definitions.hex_f9.hex_6d.Def_Development_WeilBound_CoreStatements_FlagImmersions_Transport
import Definitions.hex_42.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_RiemannExtensionOfLogGrowth
import Definitions.hex_74.hex_66.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_DegreeSheets
import Definitions.hex_86.hex_5c.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_AnalyticSubsetChartLocal
import Definitions.hex_dc.hex_86.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_DifferentiableOnOfTendstoLocallyUniformlyOn
import Definitions.hex_df.hex_19.Def_Development_WeilBound_CoreStatements_FlagImmersions_ContAtOfHoloOn
import Theorems.hex_2d.hex_14.Thm_GlobalTheory_AugCot_baseChangeAug_tmul
import Theorems.hex_c3.hex_22.Thm_GlobalTheory_AugCot_baseChangeEquiv_tmul_d
import Theorems.hex_7d.hex_50.Thm_GlobalTheory_AugCot_mvPolynomialBasis_apply
import Theorems.hex_70.hex_57.Thm_GlobalTheory_CompanionTheory_Ar_CptOrigin_IsFibreWeight_congr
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
import Theorems.hex_bb.hex_07.Thm_P2M_ReciprocityTheory_AnForm_M_isClosed_of_isAnalyticSubset__ea2fe8163d5c
import Theorems.hex_46.hex_2d.Thm_ReciprocityTheory_AnForm_M_ima_apply
import Theorems.hex_6b.hex_e7.Thm_ReciprocityTheory_AnForm_M_rea_apply
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr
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
open RootFieldNumerics
open Filter Topology ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M
open RootFieldNumerics.Desc
variable {e : ℕ} {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
namespace RootFieldNumerics.Desc
theorem _root_.solution {A : FinHolAtlas e X} {B : FinHolAtlas e Y} {h : Y → X} {S U : Set X} {f : Y → ℂ}
    (hh : HoloMap B A h) (hd : IsDegreeOff A B h 1 S) (hf : B.HoloOn (h ⁻¹' U) f) (σ : X → Y)
    (hσ : ∀ x ∉ S, h (σ x) = x) (hσ' : ∀ y, h y ∉ S → σ (h y) = y) (k : Fin A.n) {q : Fin e → ℂ}
    (hq : q ∈ (A.chart k).target) (hU : (A.chart k).symm q ∈ U) (hS : (A.chart k).symm q ∉ S) :
    AnalyticAt ℂ (fun t => f (σ ((A.chart k).symm t))) q := by
  have hSc : IsClosed S := isClosed_of_isAnalyticSubset' A hd.1
  set x := (A.chart k).symm q with hx
  obtain ⟨j, hj⟩ := B.cover (σ x)
  set p := B.chart j (σ x) with hp
  have hpt : p ∈ (B.chart j).target := (B.chart j).map_source hj
  have hsp : (B.chart j).symm p = σ x := (B.chart j).left_inv hj
  have hxs : x ∈ (A.chart k).source := (A.chart k).map_target hq
  have hhs : h ((B.chart j).symm p) ∈ (A.chart k).source := by rw [hsp, hσ x hS]; exact hxs
  let φ : (Fin e → ℂ) → Fin e → ℂ := A.chart k ∘ h ∘ (B.chart j).symm
  have hφ : AnalyticAt ℂ φ p := hh.2 j k p ⟨hpt, hhs⟩
  have hφp : φ p = q := by
    show A.chart k (h ((B.chart j).symm p)) = q
    rw [hsp, hσ x hS, hx, (A.chart k).right_inv hq]
  have hdet := hd.2.2.2.2.2 j k p hpt (by
    show h ((B.chart j).symm p) ∉ S
    rwa [hsp, hσ x hS]) hhs
  let L : (Fin e → ℂ) ≃L[ℂ] (Fin e → ℂ) := (fderiv ℂ φ p).toContinuousLinearEquivOfDetNeZero hdet
  have hL : HasFDerivAt φ (L : (Fin e → ℂ) →L[ℂ] (Fin e → ℂ)) p := by
    have := hφ.differentiableAt.hasFDerivAt
    simpa [L] using this
  have hc : ContDiffAt ℂ ⊤ φ p := hφ.contDiffAt
  have hn : (⊤ : WithTop ℕ∞) ≠ 0 := by simp
  let ψ := hc.localInverse hL hn
  have hψ : AnalyticAt ℂ ψ q := by
    have := (hc.to_localInverse hL hn).analyticAt
    rwa [hφp] at this
  have hψq : ψ q = p := by
    rw [← hφp]
    exact hc.localInverse_apply_image hL hn
  have hri : ∀ᶠ t in 𝓝 q, φ (ψ t) = t := by
    have := (hc.hasStrictFDerivAt' hL hn).eventually_right_inverse
    rw [hφp] at this
    exact this
  have hfa : AnalyticAt ℂ (f ∘ (B.chart j).symm) (ψ q) := by
    rw [hψq]
    refine hf j p ⟨hpt, ?_⟩
    show h ((B.chart j).symm p) ∈ U
    rwa [hsp, hσ x hS]
  refine (hfa.comp hψ).congr ?_
  have c1 : ContinuousAt (fun t => h ((B.chart j).symm (ψ t))) q :=
    hh.1.continuousAt.comp (ContinuousAt.comp (by rw [hψq]; exact (B.chart j).continuousAt_symm hpt) hψ.continuousAt)
  have e1 : ∀ᶠ t in 𝓝 q, h ((B.chart j).symm (ψ t)) ∈ (A.chart k).source ∩ Sᶜ :=
    c1.eventually_mem (((A.chart k).open_source.inter hSc.isOpen_compl).mem_nhds (by
      show h ((B.chart j).symm (ψ q)) ∈ _
      rw [hψq, hsp, hσ x hS]
      exact ⟨hxs, hS⟩))
  filter_upwards [hri, e1] with t h1 h2
  have h3 : (A.chart k).symm t = h ((B.chart j).symm (ψ t)) := by
    rw [← (A.chart k).left_inv h2.1]
    exact congrArg _ h1.symm
  show f ((B.chart j).symm (ψ t)) = f (σ ((A.chart k).symm t))
  rw [h3, hσ' _ h2.2]
end RootFieldNumerics.Desc
