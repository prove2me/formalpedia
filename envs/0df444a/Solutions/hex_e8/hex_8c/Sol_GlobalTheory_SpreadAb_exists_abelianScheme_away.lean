-- Prove2me | solution 1 for GlobalTheory.SpreadAb.exists_abelianScheme_away
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T22:51:15.553756+00:00
-- url     : https://prove2.me/submissions/020c3607-ec1c-4590-ba33-1a8515a53eec

import Mathlib
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_58.hex_d6.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HeckeKer
import Definitions.hex_e0.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsHolPeriods
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_71.hex_4d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_AbProj
import Definitions.hex_23.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_IsProjOverCompOfIsClosedImmersion
import Definitions.hex_e8.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_IsProjOverMorphismRestrictOfRelAmple
import Definitions.hex_2b.hex_83.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_GrpObjOfDenseOpen
import Definitions.hex_85.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_FlatOfIsSchemeTheoreticallyDominantOfFractionRing
import Definitions.hex_aa.hex_72.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_GenericFlatnessScheme
import Definitions.hex_ab.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsSmoothOfRelDimOfIsUnitProperFlat
import Definitions.hex_db.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_GeometricallyConnectedOpenConditionSmoothProject
import Definitions.hex_2e.hex_83.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_MorphismsGenericSpreadOut
import Definitions.hex_1a.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsAbelianSchemeAway
import Theorems.hex_b0.hex_a7.Thm_GlobalTheory_SpreadAb_exists_projModel
import Theorems.hex_e5.hex_a8.Thm_GlobalTheory_SpreadAb_toFrac_comp
import Theorems.hex_f5.hex_99.Thm_GlobalTheory_SpreadAb_toFrac_injective
import Theorems.hex_97.hex_a9.Thm_GlobalTheory_SpreadAb_isProper_of_isProjOver
import Theorems.hex_5d.hex_76.Thm_GlobalTheory_SpreadAb_near_smooth_connected
import Theorems.hex_a8.hex_00.Thm_GlobalTheory_SpreadAb_near_hom
import Theorems.hex_47.hex_4c.Thm_GlobalTheory_SpreadAb_grpObj_of_dominant
import Theorems.hex_cf.hex_ed.Thm_GlobalTheory_SpreadAb_isPullback_square
import Theorems.hex_71.hex_b8.Thm_GlobalTheory_AbLaw_CechOne_kerEquiv_val
import Theorems.hex_1f.hex_29.Thm_GlobalTheory_AbLaw_SecOnR_baseChangeEquiv_tmul
import Theorems.hex_90.hex_7a.Thm_GlobalTheory_AbLaw_cechLBBaseChangeIso_hom
import Theorems.hex_5e.hex_69.Thm_GlobalTheory_Descent_freeIso_hom
import Theorems.hex_ff.hex_68.Thm_GlobalTheory_ExtUnique_isSchemeTheoreticallyDominant_spec_of_injective
import Theorems.hex_10.hex_54.Thm_GlobalTheory_GenericFreeness_HasBasisAway_trans
import Theorems.hex_64.hex_27.Thm_GlobalTheory_GrSum_map_of
import Theorems.hex_68.hex_4a.Thm_GlobalTheory_IsGradedMap_comp
import Theorems.hex_a6.hex_ec.Thm_GlobalTheory_LB_pullbackIso_hom
import Theorems.hex_dc.hex_ad.Thm_GlobalTheory_ProjPoint_hom_ext
import Theorems.hex_d7.hex_e1.Thm_GlobalTheory_ProjSpace_gradedMap_apply
import Theorems.hex_98.hex_2f.Thm_GlobalTheory_ProjSpace_isProjOver_polAV
import Theorems.hex_5b.hex_0c.Thm_GlobalTheory_ProjSpace_ptEquiv_mk
import Theorems.hex_a0.hex_d7.Thm_GlobalTheory_QCoh_Qcqs_appLinearBase_apply
import Theorems.hex_f3.hex_c6.Thm_GlobalTheory_QCoh_germLinear_apply
import Theorems.hex_45.hex_23.Thm_GlobalTheory_QCoh_homAppLinear_apply
import Theorems.hex_7d.hex_4e.Thm_GlobalTheory_QCoh_resBasicOpen_apply
import Theorems.hex_1b.hex_0a.Thm_GlobalTheory_QCoh_resLinear_apply
import Theorems.hex_1a.hex_63.Thm_GlobalTheory_Wick_dividedContraction_one
import Theorems.hex_7f.hex_a6.Thm_GlobalTheory_laurentEval_single
import Theorems.hex_8e.hex_d0.Thm_GlobalTheory_locCubeMap_app_toLocCube
import Theorems.hex_86.hex_4e.Thm_GlobalTheory_locCubeMap_id
import Theorems.hex_90.hex_70.Thm_GlobalTheory_restrictPoints_val
import Theorems.hex_73.hex_57.Thm_GlobalTheory_torusCoord_apply
import Theorems.hex_69.hex_3a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsCub_comm
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.AbLaw.CechOne.kerEquiv_val
attribute [local simp] GlobalTheory.AbLaw.SecOnR.baseChangeEquiv_tmul
attribute [local simp] GlobalTheory.AbLaw.cechLBBaseChangeIso_hom
attribute [local simp] GlobalTheory.Descent.freeIso_hom
attribute [local simp] GlobalTheory.GrSum.map_of
attribute [local simp] GlobalTheory.LB.pullbackIso_hom
attribute [local simp] GlobalTheory.ProjSpace.gradedMap_apply
attribute [local simp] GlobalTheory.ProjSpace.ptEquiv_mk
attribute [local simp] GlobalTheory.QCoh.Qcqs.appLinearBase_apply
attribute [local simp] GlobalTheory.QCoh.germLinear_apply
attribute [local simp] GlobalTheory.QCoh.homAppLinear_apply
attribute [local simp] GlobalTheory.QCoh.resBasicOpen_apply
attribute [local simp] GlobalTheory.QCoh.resLinear_apply
attribute [local simp] GlobalTheory.Wick.dividedContraction_one
attribute [local simp] GlobalTheory.laurentEval_single
attribute [local simp] GlobalTheory.locCubeMap_app_toLocCube
attribute [local simp] GlobalTheory.locCubeMap_id
attribute [local simp] GlobalTheory.restrictPoints_val
attribute [local simp] GlobalTheory.torusCoord_apply



set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj TensorProduct
open GlobalTheory GlobalTheory.SpreadAb
namespace GlobalTheory.SpreadAb
theorem _root_.solution : ∀ (R K : Type) [CommRing R] [IsDomain R] [IsNoetherianRing R] [Field K] [Algebra R K] [IsFractionRing R K] (P : Out.PolAV (Sp K)), ∃ (f : R) (_ : f ≠ 0) (ψ : (Localization.Away f) →+* K) (A : Over (Sp (Localization.Away f))) (_ : GrpObj A) (φ : P.A.left ⟶ A.left), ψ.comp (algebraMap R _) = algebraMap R K ∧ IsAbelianScheme A ∧ SmoothOfRelativeDimension P.g A.hom ∧ IsGrpPullback P.A A (spMap ψ) φ := by
  intro R K _ _ _ _ _ _ P
  obtain ⟨Z, s, φ, hs, h⟩ := exists_projModel R K P.A.hom (ProjSpace.isProjOver_polAV P)
  have hpr : IsProper s := isProper_of_isProjOver hs
  have hfp : LocallyOfFinitePresentation s := inferInstance
  obtain ⟨f₀, hf₀, H₀⟩ := near_smooth_connected R K hs h P.g P.smoothDim P.isAb.geomConnected
  obtain ⟨f₁, hf₁, H₁⟩ := near_hom R K (pullback.fst s s ≫ s) s (isPullback_square h) ((μ[P.A]).left ≫ φ) (by
    rw [(isPullback_square h).w, Category.assoc, h.w, Over.w_assoc]
    rfl)
  obtain ⟨f₂, hf₂, H₂⟩ := near_hom R K s s h ((ι[P.A]).left ≫ φ) (by rw [Category.assoc, h.w, Over.w_assoc])
  obtain ⟨f₃, hf₃, H₃⟩ := near_hom R K (𝟙 _) s (IsPullback.id_vert (spMap (algebraMap R K)))
    ((η[P.A]).left ≫ φ) (by rw [Category.assoc, h.w, Over.w_assoc]; simp)
  have hf : f₀ * f₁ * f₂ * f₃ ≠ 0 := by simp [hf₀, hf₁, hf₂, hf₃]
  let R' := Localization.Away (f₀ * f₁ * f₂ * f₃)
  let c := algebraMap R R'
  have hu : IsUnit (c (f₀ * f₁ * f₂ * f₃)) := IsLocalization.Away.algebraMap_isUnit _
  simp only [map_mul, IsUnit.mul_iff] at hu
  obtain ⟨⟨⟨u₀, u₁⟩, u₂⟩, u₃⟩ := hu
  let ψ := toFrac R K hf
  have hψ : spMap ψ ≫ spMap c = spMap (algebraMap R K) := by
    rw [← Spec.map_comp, ← toFrac_comp R K hf]; rfl
  let G : Over (Sp R') := Over.mk (pullback.snd s (spMap c))
  let a : G.left ⟶ Z := pullback.fst s (spMap c)
  have hG : IsPullback a G.hom s (spMap c) := IsPullback.of_hasPullback _ _
  let φ' : P.A.left ⟶ G.left := hG.lift φ (P.A.hom ≫ spMap ψ) (by rw [h.w, Category.assoc, hψ])
  have hφ₁ : φ' ≫ a = φ := hG.lift_fst _ _ _
  have hφ₂ : φ' ≫ G.hom = P.A.hom ≫ spMap ψ := hG.lift_snd _ _ _
  have hφ : IsPullback φ' P.A.hom G.hom (spMap ψ) := IsPullback.of_right (by rwa [hφ₁, hψ]) hφ₂ hG
  obtain ⟨hsm, hgc⟩ := H₀ R' c u₀
  have hsm' : Smooth G.hom := SmoothOfRelativeDimension.smooth P.g (pullback.snd s (spMap c))
  have hpr' : IsProper G.hom := inferInstanceAs (IsProper (pullback.snd s (spMap c)))
  obtain ⟨m, hm₁, hm₂⟩ := H₁ R' c u₁ _ _ _ (isPullback_square hG).w
  obtain ⟨i, hi₁, hi₂⟩ := H₂ R' c u₂ _ _ _ hG.w
  obtain ⟨e, he₁, he₂⟩ := H₃ R' c u₃ _ (spMap c) (𝟙 _) (by simp)
  have := ExtUnique.isSchemeTheoreticallyDominant_spec_of_injective (CommRingCat.ofHom ψ) (toFrac_injective R K hf)
  have := P.isAb.comm
  have L : ∀ (Y : Over (Sp R')) (u : Y.left ⟶ Z), u ≫ s = Y.hom ≫ spMap c → ∃ v : Y ⟶ G, v.left ≫ a = u :=
    fun Y u w => ⟨Over.homMk (hG.lift u Y.hom w) (hG.lift_snd _ _ _), hG.lift_fst _ _ _⟩
  obtain ⟨m', hm'⟩ := L (G ⊗ G) m (hm₁.trans (isPullback_square hG).w)
  obtain ⟨i', hi'⟩ := L G i (hi₁.trans hG.w)
  obtain ⟨e', he'⟩ := L (𝟙_ _) e (he₁.trans ((Category.comp_id _).trans (Category.id_comp _).symm))
  obtain ⟨_, hc, hp⟩ := grpObj_of_dominant (spMap ψ) G P.A φ' hφ m' i' e'
    (fun φ₂ ⟨k₁, k₂⟩ => by
      apply hG.hom_ext
      · rw [Category.assoc, Category.assoc, hφ₁, hm']
        refine hm₂ φ₂ (pullback.hom_ext ?_ ?_)
        · rw [Category.assoc, pullback.lift_fst, pullback.lift_fst, ← hφ₁]
          exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ a) k₁).trans (Category.assoc _ _ _))
        · rw [Category.assoc, pullback.lift_snd, pullback.lift_snd, ← hφ₁]
          exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ a) k₂).trans (Category.assoc _ _ _))
      · rw [Category.assoc, Category.assoc, Over.w, hφ₂, Over.w_assoc, ← Over.w (fst G G), reassoc_of% k₁, hφ₂,
          Over.w_assoc])
    (by
      apply hG.hom_ext
      · rw [Category.assoc, Category.assoc, hφ₁, hi']
        exact hi₂ φ' hφ₁
      · rw [Category.assoc, Category.assoc, Over.w, hφ₂, Over.w_assoc])
    (by
      apply hG.hom_ext
      · rw [Category.assoc, Category.assoc, hφ₁, he']
        exact he₂ _ hψ
      · rw [Category.assoc, Category.assoc, Over.w, hφ₂, Over.w_assoc]
        exact (Category.comp_id _).trans (Category.id_comp _).symm)
  exact ⟨_, hf, ψ, G, inferInstance, φ', toFrac_comp R K hf, ⟨hc, hsm', hpr', hgc⟩, hsm, hp⟩
end GlobalTheory.SpreadAb
