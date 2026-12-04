-- Prove2me | solution 1 for GlobalTheory.StdProjChart.exists_of_bijective
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T18:44:38.226434+00:00
-- url     : https://prove2.me/submissions/4552b370-fe81-44d8-b87c-a2187d77c17f

import Mathlib
import Definitions.hex_12.hex_9a.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ChernDegreeComplex_0a34cd117852e841
import Definitions.hex_34.hex_82.Def_Development_AbelianVarietyTheory_Definitions_Divisors_AnalyticOnNhdFinChartIff
import Definitions.hex_ad.hex_55.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_ProjectiveLineFubiniStudyFacts
import Definitions.hex_1a.hex_44.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsProjSpaceStandardChartFubiniStudy
import Theorems.hex_1f.hex_29.Thm_GlobalTheory_AbLaw_SecOnR_baseChangeEquiv_tmul
import Theorems.hex_90.hex_7a.Thm_GlobalTheory_AbLaw_cechLBBaseChangeIso_hom
import Theorems.hex_bf.hex_4c.Thm_GlobalTheory_AlgChart_restr_source
import Theorems.hex_25.hex_37.Thm_GlobalTheory_Cartier_IsRegularFn_mul
import Theorems.hex_30.hex_d6.Thm_GlobalTheory_Cartier_formOf_resForm
import Theorems.hex_70.hex_f0.Thm_GlobalTheory_Chow_IsBlockHomogeneous_mul
import Theorems.hex_aa.hex_12.Thm_GlobalTheory_Cube_SemiHom_homology_cechClass
import Theorems.hex_96.hex_07.Thm_GlobalTheory_CxPts_continuousOn_ev
import Theorems.hex_c3.hex_a7.Thm_GlobalTheory_CxPts_ev_algX
import Theorems.hex_a5.hex_93.Thm_GlobalTheory_CxPts_ev_eq
import Theorems.hex_8a.hex_ac.Thm_GlobalTheory_CxPts_ev_ofHom
import Theorems.hex_d0.hex_ed.Thm_GlobalTheory_CxPts_holo_of_affine
import Theorems.hex_a5.hex_d8.Thm_GlobalTheory_CxPts_isOpen_ptsIn
import Theorems.hex_d0.hex_ef.Thm_GlobalTheory_CxPts_mem_ptsIn
import Theorems.hex_37.hex_77.Thm_GlobalTheory_CxPts_ofHom_mem
import Theorems.hex_5e.hex_69.Thm_GlobalTheory_Descent_freeIso_hom
import Theorems.hex_f6.hex_ff.Thm_GlobalTheory_DiffVanish_map
import Theorems.hex_64.hex_27.Thm_GlobalTheory_GrSum_map_of
import Theorems.hex_68.hex_4a.Thm_GlobalTheory_IsGradedMap_comp
import Theorems.hex_74.hex_c1.Thm_GlobalTheory_Kempf_interSheaf_map_hom_app
import Theorems.hex_e3.hex_78.Thm_GlobalTheory_Kempf_interSheaf_obj_obj_map
import Theorems.hex_ef.hex_3f.Thm_GlobalTheory_Kempf_interSheaf_obj_obj_obj
import Theorems.hex_55.hex_a0.Thm_GlobalTheory_Kempf_toInter_app_hom_app
import Theorems.hex_a6.hex_ec.Thm_GlobalTheory_LB_pullbackIso_hom
import Theorems.hex_26.hex_bd.Thm_GlobalTheory_Points_mem_range_map_fromSpec
import Theorems.hex_d7.hex_e1.Thm_GlobalTheory_ProjSpace_gradedMap_apply
import Theorems.hex_5b.hex_0c.Thm_GlobalTheory_ProjSpace_ptEquiv_mk
import Theorems.hex_97.hex_31.Thm_GlobalTheory_ProjVar_Var_nef_add
import Theorems.hex_a0.hex_d7.Thm_GlobalTheory_QCoh_Qcqs_appLinearBase_apply
import Theorems.hex_f6.hex_5b.Thm_GlobalTheory_QCoh_biprodSectionsEquiv_apply
import Theorems.hex_f3.hex_c6.Thm_GlobalTheory_QCoh_germLinear_apply
import Theorems.hex_45.hex_23.Thm_GlobalTheory_QCoh_homAppLinear_apply
import Theorems.hex_17.hex_6c.Thm_GlobalTheory_QCoh_pointOfPrime_primeIdealOf
import Theorems.hex_b0.hex_a7.Thm_GlobalTheory_QCoh_primeIdealOf_pointOfPrime
import Theorems.hex_7d.hex_4e.Thm_GlobalTheory_QCoh_resBasicOpen_apply
import Theorems.hex_1b.hex_0a.Thm_GlobalTheory_QCoh_resLinear_apply
import Theorems.hex_88.hex_86.Thm_GlobalTheory_QCoh_sectionsBaseLinear_apply
import Theorems.hex_1f.hex_5a.Thm_GlobalTheory_QCoh_stalkLinearEquiv_apply
import Theorems.hex_ee.hex_20.Thm_GlobalTheory_QCoh_stalkLinear_add
import Theorems.hex_7a.hex_61.Thm_GlobalTheory_QCoh_stalkLinear_zero
import Theorems.hex_4e.hex_fa.Thm_GlobalTheory_QCoh_structureRingHom_id
import Theorems.hex_df.hex_46.Thm_GlobalTheory_Segre_IsWideProduct_affine
import Theorems.hex_19.hex_66.Thm_GlobalTheory_SheafLES_map_id
import Theorems.hex_f3.hex_c1.Thm_GlobalTheory_SheafLES_map_zero_hom
import Theorems.hex_28.hex_c3.Thm_GlobalTheory_SheafLES_res_id
import Theorems.hex_19.hex_92.Thm_GlobalTheory_SheafLES_toAbSheaf_map_hom
import Theorems.hex_83.hex_e0.Thm_GlobalTheory_SheafLES_toAbSheaf_obj_obj
import Theorems.hex_b0.hex_1d.Thm_GlobalTheory_SheafPull_closedEquiv_apply
import Theorems.hex_fc.hex_64.Thm_GlobalTheory_SheafPull_pushEquiv_apply
import Theorems.hex_bb.hex_5a.Thm_GlobalTheory_TopForm_formMap_dForm
import Theorems.hex_38.hex_d8.Thm_GlobalTheory_Twist_zfun_zpowSec
import Theorems.hex_99.hex_c5.Thm_GlobalTheory_Twist_zfun_zpull
import Theorems.hex_1a.hex_63.Thm_GlobalTheory_Wick_dividedContraction_one
import Theorems.hex_04.hex_f6.Thm_GlobalTheory_altRestrictScalars_apply
import Theorems.hex_27.hex_b5.Thm_GlobalTheory_cechAbAug_apply
import Theorems.hex_46.hex_e3.Thm_GlobalTheory_cechAbCubeMap_app_apply
import Theorems.hex_82.hex_57.Thm_GlobalTheory_cechAbHMap_id
import Theorems.hex_73.hex_ea.Thm_GlobalTheory_cechAbHZeroEquiv_symm_apply
import Theorems.hex_72.hex_b0.Thm_GlobalTheory_coh_disjointEquiv_apply
import Theorems.hex_45.hex_09.Thm_GlobalTheory_coh_sigmaEquiv_lof
import Theorems.hex_c9.hex_f6.Thm_GlobalTheory_interNumOn_id
import Theorems.hex_1f.hex_47.Thm_GlobalTheory_jacAlt_apply
import Theorems.hex_8e.hex_d0.Thm_GlobalTheory_locCubeMap_app_toLocCube
import Theorems.hex_86.hex_4e.Thm_GlobalTheory_locCubeMap_id
import Theorems.hex_6c.hex_2a.Thm_GlobalTheory_powFn_powSecMk
import Theorems.hex_ae.hex_7f.Thm_GlobalTheory_powFn_secCast
import Theorems.hex_e8.hex_e6.Thm_GlobalTheory_powFn_secMul
import Theorems.hex_af.hex_71.Thm_GlobalTheory_powFn_secOfFn
import Theorems.hex_d2.hex_d2.Thm_GlobalTheory_powFn_secPow
import Theorems.hex_a8.hex_a9.Thm_GlobalTheory_presheafCechHZeroEquiv_symm_apply
import Theorems.hex_1a.hex_17.Thm_GlobalTheory_quotientMapCSupSpanLinFormEquiv_mk
import Theorems.hex_58.hex_27.Thm_GlobalTheory_quotientSpanLinFormEquiv_mk
import Theorems.hex_db.hex_dd.Thm_GlobalTheory_sectionsOn_equivOfSMul_apply
import Theorems.hex_78.hex_d6.Thm_GlobalTheory_topSelf_zero
import Theorems.hex_eb.hex_38.Thm_P2M_GlobalTheory_SheafLES___map_026ec4bafb10
import Theorems.hex_66.hex_b3.Thm_P2M_GlobalTheory_SheafLES_map___ee3a67e9aebf
import Theorems.hex_02.hex_41.Thm_P2M_GlobalTheory_cohOn___map_6ba3242e7e5e
import Theorems.hex_11.hex_b7.Thm_P2M_GlobalTheory_cohOn_map___8dd9b9fe2c60
import Theorems.hex_9a.hex_c6.Thm_P2M_GlobalTheory_exteriorPowerMapOver__Multi_e236a206a98b
import Theorems.hex_e9.hex_d1.Thm_P2M_GlobalTheory_flat_spanBaseChange_inf_subspace__a8d93c9fa254
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_47.hex_57.Thm_P2M_GlobalTheory_wedgeContract__Multi_3b1ba66efe15
import Theorems.hex_46.hex_2d.Thm_ReciprocityTheory_AnForm_M_ima_apply
import Theorems.hex_6b.hex_e7.Thm_ReciprocityTheory_AnForm_M_rea_apply
import Theorems.hex_2d.hex_43.Thm_ReciprocityTheory_ChartRestriction_G_DVR_NuGe_add
import Theorems.hex_58.hex_fc.Thm_ReciprocityTheory_ChartRestriction_G_DVR_VGe_add
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_f4.hex_00.Thm_ReciprocityTheory_L2DbarEstimates_CkR_add
import Theorems.hex_55.hex_af.Thm_ReciprocityTheory_L2DbarEstimates_CkR_comp
import Theorems.hex_83.hex_67.Thm_ReciprocityTheory_L2DbarEstimates_CkR_mul
import Theorems.hex_b2.hex_8b.Thm_ReciprocityTheory_L2DbarEstimates_Ck_add
import Theorems.hex_8a.hex_dd.Thm_ReciprocityTheory_L2DbarEstimates_Ck_mul
import Theorems.hex_ce.hex_c1.Thm_ReciprocityTheory_L2DbarEstimates_Holo_add
import Theorems.hex_23.hex_0f.Thm_ReciprocityTheory_L2DbarEstimates_Holo_mul
import Theorems.hex_61.hex_6c.Thm_ReciprocityTheory_L2DbarEstimates_LogPshAt_congr
import Theorems.hex_39.hex_ee.Thm_ReciprocityTheory_L2DbarEstimates_SmoothR_add
import Theorems.hex_fd.hex_89.Thm_ReciprocityTheory_L2DbarEstimates_SmoothR_comp
import Theorems.hex_d7.hex_58.Thm_ReciprocityTheory_L2DbarEstimates_SmoothR_mul
import Theorems.hex_a1.hex_05.Thm_ReciprocityTheory_L2DbarEstimates_Smooth_add
import Theorems.hex_cd.hex_c7.Thm_ReciprocityTheory_L2DbarEstimates_Smooth_mul
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.AbLaw.SecOnR.baseChangeEquiv_tmul
attribute [local simp] GlobalTheory.AbLaw.cechLBBaseChangeIso_hom
attribute [local simp] GlobalTheory.AlgChart.restr_source
attribute [local simp] GlobalTheory.Cartier.formOf_resForm
attribute [local simp] GlobalTheory.Cube.SemiHom.homology_cechClass
attribute [local simp] GlobalTheory.Descent.freeIso_hom
attribute [local simp] GlobalTheory.GrSum.map_of
attribute [local simp] GlobalTheory.Kempf.interSheaf_map_hom_app
attribute [local simp] GlobalTheory.Kempf.interSheaf_obj_obj_map
attribute [local simp] GlobalTheory.Kempf.interSheaf_obj_obj_obj
attribute [local simp] GlobalTheory.Kempf.toInter_app_hom_app
attribute [local simp] GlobalTheory.LB.pullbackIso_hom
attribute [local simp] GlobalTheory.ProjSpace.gradedMap_apply
attribute [local simp] GlobalTheory.ProjSpace.ptEquiv_mk
attribute [local simp] GlobalTheory.QCoh.Qcqs.appLinearBase_apply
attribute [local simp] GlobalTheory.QCoh.biprodSectionsEquiv_apply
attribute [local simp] GlobalTheory.QCoh.germLinear_apply
attribute [local simp] GlobalTheory.QCoh.homAppLinear_apply
attribute [local simp] GlobalTheory.QCoh.pointOfPrime_primeIdealOf
attribute [local simp] GlobalTheory.QCoh.primeIdealOf_pointOfPrime
attribute [local simp] GlobalTheory.QCoh.resBasicOpen_apply
attribute [local simp] GlobalTheory.QCoh.resLinear_apply
attribute [local simp] GlobalTheory.QCoh.sectionsBaseLinear_apply
attribute [local simp] GlobalTheory.QCoh.stalkLinearEquiv_apply
attribute [local simp] GlobalTheory.QCoh.stalkLinear_add
attribute [local simp] GlobalTheory.QCoh.stalkLinear_zero
attribute [local simp] GlobalTheory.QCoh.structureRingHom_id
attribute [local simp] GlobalTheory.SheafLES.map_id
attribute [local simp] GlobalTheory.SheafLES.map_zero_hom
attribute [local simp] GlobalTheory.SheafLES.res_id
attribute [local simp] GlobalTheory.SheafLES.toAbSheaf_map_hom
attribute [local simp] GlobalTheory.SheafLES.toAbSheaf_obj_obj
attribute [local simp] GlobalTheory.SheafPull.closedEquiv_apply
attribute [local simp] GlobalTheory.SheafPull.pushEquiv_apply
attribute [local simp] GlobalTheory.TopForm.formMap_dForm
attribute [local simp] GlobalTheory.Twist.zfun_zpowSec
attribute [local simp] GlobalTheory.Twist.zfun_zpull
attribute [local simp] GlobalTheory.Wick.dividedContraction_one
attribute [local simp] GlobalTheory.altRestrictScalars_apply
attribute [local simp] GlobalTheory.cechAbAug_apply
attribute [local simp] GlobalTheory.cechAbCubeMap_app_apply
attribute [local simp] GlobalTheory.cechAbHMap_id
attribute [local simp] GlobalTheory.cechAbHZeroEquiv_symm_apply
attribute [local simp] GlobalTheory.coh.disjointEquiv_apply
attribute [local simp] GlobalTheory.coh.sigmaEquiv_lof
attribute [local simp] GlobalTheory.interNumOn_id
attribute [local simp] GlobalTheory.jacAlt_apply
attribute [local simp] GlobalTheory.locCubeMap_app_toLocCube
attribute [local simp] GlobalTheory.locCubeMap_id
attribute [local simp] GlobalTheory.powFn_powSecMk
attribute [local simp] GlobalTheory.powFn_secCast
attribute [local simp] GlobalTheory.powFn_secMul
attribute [local simp] GlobalTheory.powFn_secOfFn
attribute [local simp] GlobalTheory.powFn_secPow
attribute [local simp] GlobalTheory.presheafCechHZeroEquiv_symm_apply
attribute [local simp] GlobalTheory.quotientMapCSupSpanLinFormEquiv_mk
attribute [local simp] GlobalTheory.quotientSpanLinFormEquiv_mk
attribute [local simp] GlobalTheory.sectionsOn.equivOfSMul_apply
attribute [local simp] GlobalTheory.topSelf_zero
attribute [local simp] P2M_GlobalTheory_SheafLES___map_026ec4bafb10
attribute [local simp] P2M_GlobalTheory_SheafLES_map___ee3a67e9aebf
attribute [local simp] P2M_GlobalTheory_cohOn___map_6ba3242e7e5e
attribute [local simp] P2M_GlobalTheory_cohOn_map___8dd9b9fe2c60
attribute [local simp] P2M_GlobalTheory_exteriorPowerMapOver__Multi_e236a206a98b
attribute [local simp] P2M_GlobalTheory_wedgeContract__Multi_3b1ba66efe15
attribute [local simp] ReciprocityTheory.AnForm.M.ima_apply
attribute [local simp] ReciprocityTheory.AnForm.M.rea_apply


section
open CategoryTheory AlgebraicGeometry TopologicalSpace Set Filter Topology MeasureTheory
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open ReciprocityTheory.ChartRestriction.G.Out (nonzeroLocus)
open ReciprocityTheory.AnForm.M
open GlobalTheory GlobalTheory.Cartier GlobalTheory.CxPts GlobalTheory.Points GlobalTheory.CechPic GlobalTheory.ProjVar
open ReciprocityTheory.ChartRestriction.G.DVR.FlatBC (algX)
open ReciprocityTheory.L2DbarEstimates (V)
open scoped GlobalTheory.ProjSpace
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.StdProjChart
private theorem exists_ringHom_eq_ofHom_of_mem_ptsIn {k : Type} [CommRing k] {Y : Scheme.{0}} {p : Y ⟶ Sp k}
    {σ : k →+* ℂ} {U : Y.Opens} (hU : IsAffineOpen U) (y : CxPts p σ) (hy : y ∈ ptsIn p σ U) :
    ∃ (φ : Γ(Y, U) →+* ℂ) (h : ∀ a, φ (algX p U a) = σ a), y = ofHom hU φ h := by
  obtain ⟨z, hz⟩ := mem_range_map_fromSpec p (spMap σ) hU y (mem_ptsIn.1 hy)
  obtain ⟨y1, hy1⟩ := y
  have hz1 : y1 = Spec.map (Spec.preimage z.1) ≫ hU.fromSpec := by
    rw [Spec.map_preimage]
    exact (congrArg Subtype.val hz).symm
  subst hz1
  have hvq : ∀ f : Γ(Y, U), ev p σ U f ⟨_, hy1⟩ = (Spec.preimage z.1).hom f := by
    intro f
    rw [ev_eq hy]
    unfold evHom
    have h2 := valMap_specMap_fromSpec hU (Spec.preimage z.1) hy
    exact congrArg (fun φ => CommRingCat.Hom.hom φ f) h2
  refine ⟨(Spec.preimage z.1).hom, fun a => ?_, ?_⟩
  · rw [← hvq]
    exact ev_algX hy a
  · apply Subtype.ext
    rfl
private theorem differentiable_eval₂ {k : Type} [CommRing k] (σ : k →+* ℂ) {D : ℕ}
    (P : MvPolynomial (Fin D) k) :
    Differentiable ℂ (fun v : V D => MvPolynomial.eval₂ σ (fun a => v.ofLp a) P) := by
  induction P using MvPolynomial.induction_on with
  | C c => simp
  | add P Q hP hQ =>
    have hPQ := hP.add hQ
    simp only [MvPolynomial.eval₂_add]
    exact hPQ
  | mul_X P a hP =>
    simp only [MvPolynomial.eval₂_mul, MvPolynomial.eval₂_X]
    exact hP.mul ((EuclideanSpace.proj (𝕜 := ℂ) a).differentiable)
end GlobalTheory.StdProjChart
end
end

set_option autoImplicit false
open CategoryTheory AlgebraicGeometry TopologicalSpace Set Filter Topology MeasureTheory
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open ReciprocityTheory.ChartRestriction.G.Out (nonzeroLocus)
open ReciprocityTheory.AnForm.M
open GlobalTheory GlobalTheory.Cartier GlobalTheory.CxPts GlobalTheory.Points GlobalTheory.CechPic GlobalTheory.ProjVar
open ReciprocityTheory.ChartRestriction.G.DVR.FlatBC (algX)
open ReciprocityTheory.L2DbarEstimates (V)
open scoped GlobalTheory.ProjSpace
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.StdProjChart
namespace GlobalTheory.StdProjChart
theorem _root_.solution {k : Type} [CommRing k] {Y : Scheme.{0}} {p : Y ⟶ Sp k} (σ : k →+* ℂ) {D : ℕ}
    {U : Y.Opens} (hU : IsAffineOpen U) (x : Fin D → Γ(Y, U))
    (hx : Function.Bijective (MvPolynomial.eval₂Hom (algX p U) x)) :
    ∃ c : AlgChart p σ D, c.e.source = ptsIn p σ U ∧ c.e.target = Set.univ ∧
      ∀ v a, ev p σ U (x a) (c.e.symm v) = v.ofLp a := by
  classical
  let Φ : MvPolynomial (Fin D) k ≃+* Γ(Y, U) :=
    RingEquiv.ofBijective (MvPolynomial.eval₂Hom (algX p U) x) hx
  have hΦC : ∀ c, Φ.symm (algX p U c) = MvPolynomial.C c := by
    intro c
    apply Φ.injective
    simp [Φ]
  have hΦX : ∀ a, Φ.symm (x a) = MvPolynomial.X a := by
    intro a
    apply Φ.injective
    simp [Φ]
  let φv : V D → (Γ(Y, U) →+* ℂ) := fun v =>
    (MvPolynomial.eval₂Hom σ (fun a => v.ofLp a)).comp Φ.symm.toRingHom
  have hφC : ∀ v c, φv v (algX p U c) = σ c := by
    intro v c
    simp [φv, hΦC]
  have hφX : ∀ v a, φv v (x a) = v.ofLp a := by
    intro v a
    simp [φv, hΦX]
  let g : V D → CxPts p σ := fun v => ofHom hU (φv v) (hφC v)
  let f : CxPts p σ → V D := fun y => WithLp.toLp 2 (fun a => ev p σ U (x a) y)
  have hg : ∀ v a, ev p σ U (x a) (g v) = v.ofLp a := by
    intro v a
    simp only [g, ev_ofHom, hφX]
  have hfg : ∀ v, f (g v) = v := by
    intro v
    ext a
    simp [f, hg]
  have hgf : ∀ y ∈ ptsIn p σ U, g (f y) = y := by
    intro y hy
    obtain ⟨ψ, hψ, rfl⟩ := exists_ringHom_eq_ofHom_of_mem_ptsIn hU y hy
    have he : φv (f (ofHom hU ψ hψ)) = ψ := by
      apply RingHom.ext
      intro t
      obtain ⟨P, rfl⟩ := Φ.surjective t
      show (φv (f (ofHom hU ψ hψ))).comp (Φ : MvPolynomial (Fin D) k →+* Γ(Y, U)) P =
        ψ.comp (Φ : MvPolynomial (Fin D) k →+* Γ(Y, U)) P
      congr 1
      apply MvPolynomial.ringHom_ext
      · intro c
        simp [Φ, hφC, hψ]
      · intro a
        simp [Φ, hφX, f, ev_ofHom]
    simp only [g]
    congr 1
  have hd := holo_of_affine hU isOpen_univ (s := g) (fun v _ => ofHom_mem hU _ _)
    (fun t => by
      have : ev p σ U t ∘ g = fun v => MvPolynomial.eval₂ σ (fun a => v.ofLp a) (Φ.symm t) := by
        funext v
        simp [g, ev_ofHom, φv]
      rw [this]
      exact (differentiable_eval₂ σ _).differentiableOn)
  let e : OpenPartialHomeomorph (CxPts p σ) (V D) :=
    { toFun := f
      invFun := g
      source := ptsIn p σ U
      target := Set.univ
      map_source' := fun _ _ => Set.mem_univ _
      map_target' := fun v _ => ofHom_mem hU _ _
      left_inv' := hgf
      right_inv' := fun v _ => hfg v
      open_source := isOpen_ptsIn U
      open_target := isOpen_univ
      continuousOn_toFun := (PiLp.continuous_toLp 2 _).comp_continuousOn
        (continuousOn_pi.2 fun a => continuousOn_ev (x a))
      continuousOn_invFun := hd.1 }
  let c : AlgChart p σ D :=
    { e := e
      U := U
      affine := hU
      x := x
      etale := RingHom.Etale.of_bijective hx
      source_subset := subset_rfl
      apply_eq := fun y _ a => rfl
      holo := hd.2 }
  exact ⟨c, rfl, rfl, fun v a => hg v a⟩
end GlobalTheory.StdProjChart
