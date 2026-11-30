-- Prove2me | solution 1 for SheetDecomposition.holCoord
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T17:52:40.677135+00:00
-- url     : https://prove2.me/submissions/ed6d93e8-40b5-4ee8-8790-57571742e703

import Definitions.hex_b4.hex_3f.Def_Development_WeilBound_CoreStatements_VolumeEquality_BaseUnifDefsB
import Definitions.hex_f4.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_VerticalDerivativeInCoordinates
import Definitions.hex_dc.hex_86.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_DifferentiableOnOfTendstoLocallyUniformlyOn
import Definitions.hex_8e.hex_92.Def_Development_WeilBound_CoreStatements_VolumeEquality_BaseUnifCoord
import Theorems.hex_76.hex_7a.Thm_SheetDecomposition_exists_frac
import Theorems.hex_6d.hex_83.Thm_SheetDecomposition_analyticAt_of_forms
import Theorems.hex_7f.hex_80.Thm_SheetDecomposition_snd_of_mul_eq
import Theorems.hex_2d.hex_14.Thm_GlobalTheory_AugCot_baseChangeAug_tmul
import Theorems.hex_c3.hex_22.Thm_GlobalTheory_AugCot_baseChangeEquiv_tmul_d
import Theorems.hex_7d.hex_50.Thm_GlobalTheory_AugCot_mvPolynomialBasis_apply
import Theorems.hex_de.hex_c4.Thm_GlobalTheory_CompanionTheory_Ar_PB_VertClose_symm
import Theorems.hex_fc.hex_bf.Thm_GlobalTheory_CompanionTheory_Ar_SecNorm_mul
import Theorems.hex_ed.hex_9a.Thm_GlobalTheory_EigenSplit_coe_eigenBaseChangeEquiv_tmul
import Theorems.hex_56.hex_4a.Thm_GlobalTheory_FibreDeriv_top_le_preimage_eps
import Theorems.hex_ea.hex_23.Thm_GlobalTheory_IsBicharacter_mul
import Theorems.hex_94.hex_66.Thm_GlobalTheory_PDivGroup_muLieGen_dlogT
import Theorems.hex_24.hex_51.Thm_GlobalTheory_PDiv_digit_zero
import Theorems.hex_af.hex_03.Thm_GlobalTheory_PDiv_muChar_muT
import Theorems.hex_68.hex_b8.Thm_GlobalTheory_SCV_analyticAt_of_differentiableOn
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
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_9f.hex_03.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_Tri_prod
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
open SheetDecomposition
open AlgebraicGeometry CategoryTheory Filter Topology Matrix
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CompanionTheory.Ar
open GlobalTheory.TangentOrigin
namespace SheetDecomposition
theorem _root_.solution : HolCoord := by
  intro Z n g B e A _ v ψ w hB hol hψ hder huniq t₀ ht₀
  refine analyticAt_of_forms w t₀ fun z hz => ?_

  obtain ⟨U, h₀, f, hf⟩ : ∃ (U : Z.Opens) (_ : ⊤ ≤ (spMap (dualMap (ψ t₀)) ≫ v) ⁻¹ᵁ U) (f : Γ(Z, U)),
      fderiv ℂ (fun z => valAt' (e t₀ z) U f) 0 z ≠ 0 := by
    by_contra hn
    push Not at hn
    have h' : IsDerivAt0 (e t₀) (w t₀ + z) (spMap (dualMap (ψ t₀)) ≫ v) :=
      ⟨(hder t₀ ht₀).1, fun U h f => by rw [map_add, hn U h f, add_zero]; exact (hder t₀ ht₀).2 U h f⟩
    have := huniq t₀ ht₀ _ _ _ h' (hder t₀ ht₀)
    exact hz (by simpa using this)
  have h00 : ⊤ ≤ e t₀ 0 ⁻¹ᵁ U := (GlobalTheory.FibreDeriv.top_le_preimage_eps _ _ (hder t₀ ht₀).1 U).1 h₀
  let G : (Fin n → ℂ) × (Fin g → ℂ) → ℂ := fun bz => valAt' (e bz.1 bz.2) U f
  have hG : AnalyticAt ℂ G (t₀, 0) :=
    GlobalTheory.SCV.analyticAt_of_differentiableOn (hol U f).2 ((hol U f).1.mem_nhds ⟨⟨ht₀, trivial⟩, h00⟩)
  have hι : AnalyticAt ℂ (fun t : Fin n → ℂ => ((t, 0) : (Fin n → ℂ) × (Fin g → ℂ))) t₀ :=
    analyticAt_id.prod analyticAt_const
  have hslice : ∀ t, DifferentiableAt ℂ G (t, 0) → ∀ u,
      fderiv ℂ (fun z => valAt' (e t z) U f) 0 u = fderiv ℂ G (t, 0) (0, u) := fun t ht u => by
    have h1 : HasFDerivAt (fun z : Fin g → ℂ => ((t, z) : (Fin n → ℂ) × (Fin g → ℂ)))
        (ContinuousLinearMap.inr ℂ _ _) 0 := hasFDerivAt_prodMk_right t 0
    have h2 := ht.hasFDerivAt.comp (0 : Fin g → ℂ) h1
    have h3 := h2.fderiv
    exact congrArg (fun T => T u) h3
  obtain ⟨a, r, k, hr0, hfr⟩ := exists_frac v U f (dualMap (ψ t₀)) h₀
  have hψa : ∀ x, AnalyticAt ℂ (fun t => ψ t x) t₀ := fun x =>
    GlobalTheory.SCV.analyticAt_of_differentiableOn (hψ x) (hB.mem_nhds ht₀)
  have hfst : ∀ t (x : DualNumber A), (dualMap (ψ t) x).fst = ψ t x.fst := fun t x => by simp [dualMap]
  have hsnd : ∀ t (x : DualNumber A), (dualMap (ψ t) x).snd = ψ t x.snd := fun t x => by simp [dualMap]
  have hpow : ∀ t, ψ t r.fst ≠ 0 → ψ t (r ^ k).fst ≠ 0 := fun t ht => by
    rw [TrivSqZeroExt.fst_pow, map_pow]
    exact pow_ne_zero _ ht
  rw [hfst] at hr0
  refine ⟨fun t => (fderiv ℂ G (t, 0)).toLinearMap.comp (LinearMap.inr ℂ _ _),
    fun t => (ψ t a.snd * ψ t (r ^ k).fst - ψ t a.fst * ψ t (r ^ k).snd) / ψ t (r ^ k).fst ^ 2, fun u => ?_, ?_, ?_, ?_⟩
  · have h1 : AnalyticAt ℂ (fun t : Fin n → ℂ => fderiv ℂ G (t, 0)) t₀ := hG.fderiv.comp_of_eq hι rfl
    exact ((ContinuousLinearMap.apply ℂ ℂ ((0, u) : (Fin n → ℂ) × (Fin g → ℂ))).analyticAt _).comp h1
  · exact (((hψa _).mul (hψa _)).sub ((hψa _).mul (hψa _))).div ((hψa _).pow 2) (pow_ne_zero _ (hpow _ hr0))
  · filter_upwards [hB.mem_nhds ht₀, (hψa r.fst).continuousAt.eventually_ne hr0,
      hι.continuousAt.eventually hG.eventually_analyticAt] with t ht hne hGt
    obtain ⟨hU, he⟩ := hfr (dualMap (ψ t)) (by rwa [hfst])
    rw [← map_pow] at he
    have h1 := snd_of_mul_eq he (by rw [hfst]; exact hpow t hne)
    rw [hfst, hfst, hsnd, hsnd] at h1
    rw [← h1]
    exact (hslice t hGt.differentiableAt (w t)).symm.trans ((hder t ht).2 U hU f).symm
  · exact fun h => hf ((hslice t₀ hG.differentiableAt z).trans h)
end SheetDecomposition
