-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Giv.Push.sheet_density_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T16:06:28.724448+00:00
-- url     : https://prove2.me/submissions/59eb12cf-8740-47c7-8e07-ec9098f620c6

import Mathlib
import Definitions.hex_aa.hex_99.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_StatementsPtsBddConv
import Definitions.hex_96.hex_92.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_FlagIndices
import Definitions.hex_a6.hex_ac.Def_GroundTheory_HeightsAndTheta_Heights_AnalyticLimit_StLemmaETailMass
import Definitions.hex_bd.hex_4f.Def_ReciprocityTheory_AnalyticForms_LeviForms_IsRegFamilyInhabitStatement
import Definitions.hex_be.hex_7b.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterRes
import Definitions.hex_eb.hex_93.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_PModelFibreSumAeSheet
import Definitions.hex_c8.hex_6d.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_PModelFibreFinite
import Definitions.hex_6e.hex_a6.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_LintegralFibSum
import Definitions.hex_be.hex_2a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterBridgeI
import Definitions.hex_05.hex_7a.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_MixedDensityNonnegOffNullSet
import Definitions.hex_8e.hex_2e.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_LocDensDivJacN
import Definitions.hex_f8.hex_f3.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_ChartIntegralPotentialLocallyFinite
import Theorems.hex_0a.hex_cf.Thm_GlobalTheory_CompanionTheory_Ar_Giv_Push_exists_localInverse
import Theorems.hex_d4.hex_b5.Thm_GlobalTheory_CompanionTheory_Ar_Giv_Push_sheet_cxHessian
import Theorems.hex_31.hex_a8.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_add
import Theorems.hex_44.hex_64.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_mkSection
import Theorems.hex_91.hex_33.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_neg
import Theorems.hex_13.hex_f9.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_sub
import Theorems.hex_69.hex_95.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_zero
import Theorems.hex_b1.hex_db.Thm_P2M_GroundTheory_Heights__Heights_CP_liftCLM_apply_9967eb0e0ab3
import Theorems.hex_c8.hex_1a.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_one_661faae583ac
import Theorems.hex_51.hex_30.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_zero_4f3b615e7508
import Theorems.hex_40.hex_d7.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_ModelFibreSumAlmostEverywhere_mem_fibre_data_23de762adfbc
import Theorems.hex_25.hex_92.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_ModelFibreSumAlmostEverywhere_proj_eq_of_segre_5e731bf6115c
import Theorems.hex_4a.hex_d8.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_ModelFibreSumAlmostEverywhere_psi_zero_ne_of_not_mem_bad_4a4c61b8eccd
import Theorems.hex_b9.hex_9e.Thm_ReciprocityTheory_AnForm_A_maDens_comp
import Theorems.hex_46.hex_2d.Thm_ReciprocityTheory_AnForm_M_ima_apply
import Theorems.hex_6b.hex_e7.Thm_ReciprocityTheory_AnForm_M_rea_apply
import Theorems.hex_8a.hex_1c.Thm_ReciprocityTheory_AnForm_Osgood_osgood
import Theorems.hex_4b.hex_6a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_maDensity_eq_maDens
import Theorems.hex_c9.hex_ca.Thm_ReciprocityTheory_ChartRestriction_G_Geo_osgood
import Theorems.hex_f2.hex_93.Thm_ReciprocityTheory_ChartRestriction_G_Geo_sheet_analyticAt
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
attribute [local simp] P2M_GroundTheory_Heights__Heights_CP_liftCLM_apply_9967eb0e0ab3
attribute [local simp] P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_one_661faae583ac
attribute [local simp] P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_zero_4f3b615e7508
attribute [local simp] ReciprocityTheory.AnForm.M.ima_apply
attribute [local simp] ReciprocityTheory.AnForm.M.rea_apply



set_option autoImplicit false
open MvPolynomial MeasureTheory Filter Topology ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M ReciprocityTheory.ChartRestriction.G.Geo GroundTheory.Heights₂.Heights.LowerBoundFree
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Giv GlobalTheory.CompanionTheory.Ar.Giv.Push
open GroundTheory.Heights₂.Heights.LowerBoundFree.ModelFibreSumAlmostEverywhere
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)] {P : Ideal (MRing ι)} {e : ℕ}
namespace GlobalTheory.CompanionTheory.Ar.Giv.Push
theorem _root_.solution (M : CxModel P e) (Ψ : (((k : K) → ι k) → ℂ) →ₗ[ℂ] (Fin (e + 1) → ℂ))
    (E : Set M.Xc) (x : M.Xc) (hx : x ∉ modelBad M Ψ E) {γ' : (Fin e → ℂ) → (Σ k, ι k) → ℂ}
    (hγ' : IsSheet P Ψ (modelQ M Ψ x) (modelW M Ψ x) γ') (c : Fin e → ℝ) (B : Fin e → HermLine ι)
    (Φ : Fin e → LocPot M.Xc)
    (hsm : ∀ i, ContDiffAt ℝ 2 ((Φ i).φ x ∘ (M.atlas.chart (chartIdx M.atlas x)).symm)
      (M.atlas.chart (chartIdx M.atlas x) x))
    (hsec : ∀ i, ∃ U : Set M.Xc, IsOpen U ∧ x ∈ U ∧ ∃ s : M.Xc → (Σ k, ι k) → ℂ,
      (∀ y' ∈ U, s y' ∈ mcPts P ∧ M.proj (s y') = y') ∧ (∀ p, M.atlas.HoloOn U fun y' => s y' p) ∧
      ∃ G : M.Xc → ℂ, M.atlas.HoloOn U G ∧
        ∀ y' ∈ U, (Φ i).φ x y' - c i * Real.log ((B i).h (s y')) = (G y').re) :
    maDensity (fun i y' => c i * Real.log ((B i).h (γ' y'))) (modelQ M Ψ x) =
      pushDens M.atlas Φ (modelQ M Ψ) x := by
  set j := chartIdx M.atlas x with hjdef
  have hj : x ∈ (M.atlas.chart j).source := Classical.choose_spec (M.atlas.cover x)
  set u := M.atlas.chart j x with hudef
  have hsu : (M.atlas.chart j).symm u = x := (M.atlas.chart j).left_inv hj
  have hu : u ∈ (M.atlas.chart j).target := (M.atlas.chart j).map_source hj
  obtain ⟨σ, hσ, hσy, hnorm, hV⟩ := exists_localInverse M Ψ E x hx j hj
  have han : AnalyticAt ℂ γ' (modelQ M Ψ x) := sheet_analyticAt osgood hγ'
  have hz' : γ' (modelQ M Ψ x) ∈ mcPts P := hγ'.2.self_of_nhds.2.1
  have hproj : M.proj (γ' (modelQ M Ψ x)) = x :=
    proj_eq_of_segre M hz' _ (inv_ne_zero (psi_zero_ne_of_not_mem_bad M Ψ hx)) hγ'.1
  have hcont : Tendsto (fun y' => M.proj (γ' y')) (𝓝 (modelQ M Ψ x)) (𝓝 x) := by
    have h1 : Tendsto γ' (𝓝 (modelQ M Ψ x)) (𝓝[mcPts P] γ' (modelQ M Ψ x)) :=
      tendsto_nhdsWithin_iff.mpr ⟨han.continuousAt.tendsto, hγ'.2.mono fun _ h => h.2.1⟩
    have h2 := (M.cont _ hz').tendsto.comp h1
    rwa [hproj] at h2
  have hpts : ∀ᶠ y' in 𝓝 (modelQ M Ψ x),
      γ' y' ∈ mcPts P ∧ M.proj (γ' y') = (M.atlas.chart j).symm (σ y') := by
    filter_upwards [hγ'.2, hcont.eventually hV] with y' ⟨_, h1, h2⟩ ⟨h3, h4⟩
    obtain ⟨-, hq, -⟩ := mem_fibre_data M Ψ h1 h2
    rw [hq] at h3
    exact ⟨h1, by rw [h3, (M.atlas.chart j).left_inv h4]⟩
  have hH : ∀ i, cxHessian (fun y' => c i * Real.log ((B i).h (γ' y'))) (modelQ M Ψ x) =
      cxHessian (((Φ i).φ x ∘ (M.atlas.chart j).symm) ∘ σ) (modelQ M Ψ x) := by
    intro i
    obtain ⟨U, hU, hxU, s, hs, hsa, G, hG, hpot⟩ := hsec i
    exact sheet_cxHessian M hσ hσy hu hsu han hpts (B i) (c i) _ (hsm i) hU hxU hs hsa hG hpot
  have hma : maDensity (fun i y' => c i * Real.log ((B i).h (γ' y'))) (modelQ M Ψ x) =
      maDensity (fun i => ((Φ i).φ x ∘ (M.atlas.chart j).symm) ∘ σ) (modelQ M Ψ x) := by
    simp only [maDensity, hH]
  have hloc : ReciprocityTheory.AnForm.maDens (fun i => (Φ i).φ x ∘ (M.atlas.chart j).symm) u =
      locDens M.atlas Φ j u := by
    unfold locDens
    rw [hsu]
    rfl
  have hpush : pushDens M.atlas Φ (modelQ M Ψ) x = locDens M.atlas Φ j u /
      ‖LinearMap.det (fderiv ℂ (modelQ M Ψ ∘ (M.atlas.chart j).symm) u :
        (Fin e → ℂ) →ₗ[ℂ] (Fin e → ℂ))‖ ^ 2 := rfl
  rw [hma, maDensity_eq_maDens, ReciprocityTheory.AnForm.A.maDens_comp
    (fun i => (Φ i).φ x ∘ (M.atlas.chart j).symm) σ _ hσ (fun i => by rw [hσy]; exact hsm i),
    hnorm, hσy, hloc, hpush, div_eq_mul_inv]
end GlobalTheory.CompanionTheory.Ar.Giv.Push
