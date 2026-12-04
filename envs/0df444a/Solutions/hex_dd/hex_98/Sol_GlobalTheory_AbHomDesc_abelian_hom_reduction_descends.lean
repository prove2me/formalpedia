-- Prove2me | solution 1 for GlobalTheory.AbHomDesc.abelian_hom_reduction_descends
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T01:16:58.794812+00:00
-- url     : https://prove2.me/submissions/1b5d8634-9c7f-4a76-be38-b4b0dd9093d9

import Mathlib
import Definitions.hex_76.hex_74.Def_Development_AbelianVarietyTheory_Definitions_Divisors_PrimitiveCrystalHodgeLiftClasses
import Definitions.hex_ca.hex_4c.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__IsNoetherianRingDualNumber_cfe0f04a08bf1696
import Definitions.hex_fa.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IotaCompTrans
import Definitions.hex_df.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AbelianSchemeDescendsToFinitelyGeneratedSubringStatement
import Definitions.hex_45.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_ExistsFiniteTypeSubringAdjoin
import Definitions.hex_4f.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_MorphismDescendsToSubring
import Definitions.hex_16.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_SemistableExtensionMultiplesOfSemistable
import Definitions.hex_ab.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsSmoothOfRelDimOfIsUnitProperFlat
import Definitions.hex_fe.hex_67.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_IsSchemeTheoreticallyDominantSpecOfInjective
import Definitions.hex_da.hex_44.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsGrpPullbackFactor
import Definitions.hex_c2.hex_73.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_BCTools
import Definitions.hex_db.hex_7c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_SabComp
import Definitions.hex_e7.hex_35.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_SabPull
import Definitions.hex_b7.hex_39.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AbelianHomReductionDescendsFinitelyGenerated
import Theorems.hex_4c.hex_9f.Thm_GlobalTheory_AbHomDesc_exists_baseChange_subring
import Theorems.hex_2e.hex_f4.Thm_GlobalTheory_AbHomDesc_exists_finset_le_of_finiteType
import Theorems.hex_be.hex_dd.Thm_GlobalTheory_AbHomDesc_exists_isPullback_reductions
import Theorems.hex_74.hex_1c.Thm_GlobalTheory_AbHomDesc_morphism_descends_to_reduction
import Theorems.hex_0c.hex_9d.Thm_GlobalTheory_AbHomDesc_exists_isGrpPullback_reduction
import Theorems.hex_a1.hex_e0.Thm_GlobalTheory_AbHomDesc_iota_comp_mk
import Theorems.hex_2f.hex_0d.Thm_GlobalTheory_AbHomDesc_iota_comp_trans
import Theorems.hex_f2.hex_38.Thm_GlobalTheory_AbHomDesc_iota_injective
import Theorems.hex_57.hex_e8.Thm_GlobalTheory_AbLaw_CubeGen_TrivAt_comp
import Theorems.hex_4d.hex_69.Thm_GlobalTheory_DominatesStalk_comap
import Theorems.hex_ea.hex_00.Thm_GlobalTheory_ExtUnique_isMonHom_of_isGrpPullback
import Theorems.hex_ff.hex_68.Thm_GlobalTheory_ExtUnique_isSchemeTheoreticallyDominant_spec_of_injective
import Theorems.hex_aa.hex_01.Thm_GlobalTheory_FunDescent_hom_ext
import Theorems.hex_25.hex_3e.Thm_GlobalTheory_IsAdicFamily_comp
import Theorems.hex_68.hex_4a.Thm_GlobalTheory_IsGradedMap_comp
import Theorems.hex_19.hex_d2.Thm_GlobalTheory_KeyTf_exists_finiteType_subring_adjoin
import Theorems.hex_3a.hex_bd.Thm_GlobalTheory_LaurentConst_hom_ext
import Theorems.hex_35.hex_34.Thm_GlobalTheory_MemKL_comp
import Theorems.hex_dc.hex_ad.Thm_GlobalTheory_ProjPoint_hom_ext
import Theorems.hex_00.hex_fc.Thm_GlobalTheory_Retract_smooth
import Theorems.hex_35.hex_8f.Thm_GlobalTheory_SS_Smoothening_Cov_trans
import Theorems.hex_97.hex_b5.Thm_GlobalTheory_SS_Translates_Ext_comp
import Theorems.hex_d0.hex_64.Thm_GlobalTheory_Serre_Lie_map_comp
import Theorems.hex_20.hex_3d.Thm_GlobalTheory_SqZero_IsAway_lift
import Theorems.hex_b9.hex_12.Thm_GlobalTheory_T_abelianScheme_descends_to_finitelyGenerated_subring
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_UU_CubWeil_comp
import Theorems.hex_e9.hex_35.Thm_GlobalTheory_UU_InK_comp
import Theorems.hex_5e.hex_67.Thm_GlobalTheory_UU_IsCPMap_comp
import Theorems.hex_6a.hex_cf.Thm_GlobalTheory_UU_TorusCompat_trans
import Theorems.hex_bc.hex_b1.Thm_GlobalTheory_WeilCube_IsRatio_comp
import Theorems.hex_17.hex_1c.Thm_GlobalTheory_powGr_map_comp
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_ac.hex_ab.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_isGrpPullback_pullback


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj DividedPowers
open ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CatCoh GlobalTheory.Cris GlobalTheory.DeRham GlobalTheory.SqLift GlobalTheory.Published GlobalTheory.Published.GrothendieckMessing
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
noncomputable section
open GlobalTheory GlobalTheory.AbHomDesc
namespace GlobalTheory.AbHomDesc
theorem _root_.solution : ∀ (R : Type) [CommRing R] (I : Ideal R) (R₀ : Type) [CommRing R₀] (π : R →+* R₀),
    Function.Surjective π → RingHom.ker π = I →
  ∀ (g : ℕ) (A₀ : Over (Sp R₀)) [GrpObj A₀] (A : Over (Sp R)) [GrpObj A] (i : A₀.left ⟶ A.left),
    IsGrpPullback A₀ A (spMap π) i → IsAbelianScheme A → SmoothOfRelativeDimension g A.hom →
  ∀ (g' : ℕ) (B₀ : Over (Sp R₀)) [GrpObj B₀] (B : Over (Sp R)) [GrpObj B] (j : B₀.left ⟶ B.left),
    IsGrpPullback B₀ B (spMap π) j → IsAbelianScheme B → SmoothOfRelativeDimension g' B.hom →
  ∀ (f₀ : A₀ ⟶ B₀) [IsMonHom f₀],
  ∃ (S : Subring R) (ι₀ : (S ⧸ I.comap S.subtype) →+* R₀)
    (AS₀ : Over (Sp (S ⧸ I.comap S.subtype))) (_ : GrpObj AS₀) (AS : Over (Sp S)) (_ : GrpObj AS) (iS : AS₀.left ⟶ AS.left)
    (BS₀ : Over (Sp (S ⧸ I.comap S.subtype))) (_ : GrpObj BS₀) (BS : Over (Sp S)) (_ : GrpObj BS) (jS : BS₀.left ⟶ BS.left)
    (fS₀ : AS₀ ⟶ BS₀) (φA : A.left ⟶ AS.left) (φB : B.left ⟶ BS.left) (ψA : A₀.left ⟶ AS₀.left) (ψB : B₀.left ⟶ BS₀.left),
    Algebra.FiniteType ℤ S ∧ ι₀.comp (Ideal.Quotient.mk (I.comap S.subtype)) = π.comp S.subtype ∧ IsMonHom fS₀ ∧
    IsGrpPullback AS₀ AS (spMap (Ideal.Quotient.mk (I.comap S.subtype))) iS ∧
    IsGrpPullback BS₀ BS (spMap (Ideal.Quotient.mk (I.comap S.subtype))) jS ∧
    IsAbelianScheme AS ∧ SmoothOfRelativeDimension g AS.hom ∧ IsAbelianScheme BS ∧ SmoothOfRelativeDimension g' BS.hom ∧
    IsGrpPullback A AS (spMap S.subtype) φA ∧ IsGrpPullback B BS (spMap S.subtype) φB ∧
    IsGrpPullback A₀ AS₀ (spMap ι₀) ψA ∧ IsGrpPullback B₀ BS₀ (spMap ι₀) ψB ∧
    i ≫ φA = ψA ≫ iS ∧ j ≫ φB = ψB ≫ jS ∧ f₀.left ≫ ψB = ψA ≫ fS₀.left := by
  intro R _ I R₀ _ π hπ hI g A₀ _ A _ i hA hAab hAsm g' B₀ _ B _ j hB hBab hBsm f₀ _

  obtain ⟨S₀, AS₀, _, φA₀, -, hfg₀, hAS₀ab, hAS₀sm, hφA₀⟩ := GlobalTheory.T.abelianScheme_descends_to_finitelyGenerated_subring R g A ∅ hAab hAsm
  obtain ⟨F₀, hF₀⟩ := exists_finset_le_of_finiteType R S₀ hfg₀
  obtain ⟨S₁, BS₁, _, φB₁, hF₀S₁, hfg₁, hBS₁ab, hBS₁sm, hφB₁⟩ := GlobalTheory.T.abelianScheme_descends_to_finitelyGenerated_subring R g' B F₀ hBab hBsm
  obtain ⟨AS₁, _, φA₁, -, hAS₁ab, hAS₁sm, hφA₁, -, -⟩ :=
    exists_baseChange_subring R S₀ S₁ (hF₀ S₁ hF₀S₁) g A AS₀ φA₀ hAS₀ab hAS₀sm hφA₀

  obtain ⟨ψA, hψA, hiA⟩ := exists_isGrpPullback_reduction R I R₀ π hI S₁ A₀ A i AS₁ φA₁ hA hφA₁
  obtain ⟨ψB, hψB, hiB⟩ := exists_isGrpPullback_reduction R I R₀ π hI S₁ B₀ B j BS₁ φB₁ hB hφB₁
  have wA : ψA ≫ pullback.snd AS₁.hom (spMap (Ideal.Quotient.mk (I.comap S₁.subtype))) =
      A₀.hom ≫ spMap (iota I π hI S₁) := hψA.1.w
  have wB : ψB ≫ pullback.snd BS₁.hom (spMap (Ideal.Quotient.mk (I.comap S₁.subtype))) =
      B₀.hom ≫ spMap (iota I π hI S₁) := hψB.1.w

  have := hAS₁ab.proper
  have := hBS₁ab.smooth
  have hw : (f₀.left ≫ ψB) ≫ pullback.snd BS₁.hom (spMap (Ideal.Quotient.mk (I.comap S₁.subtype))) =
      ψA ≫ pullback.snd AS₁.hom (spMap (Ideal.Quotient.mk (I.comap S₁.subtype))) := by
    rw [Category.assoc, wB, wA, ← Category.assoc, Over.w f₀]
  obtain ⟨F, hF⟩ := morphism_descends_to_reduction R I R₀ π hπ hI S₁ A₀.left _ _ A₀.hom
    (pullback.snd AS₁.hom (spMap (Ideal.Quotient.mk (I.comap S₁.subtype))))
    (pullback.snd BS₁.hom (spMap (Ideal.Quotient.mk (I.comap S₁.subtype)))) ψA (f₀.left ≫ ψB) hψA.1 hw

  obtain ⟨S', h, hFS, hfg'⟩ := GlobalTheory.KeyTf.exists_finiteType_subring_adjoin R S₁ F hfg₁
  obtain ⟨AS', _, φA', ρA, hAS'ab, hAS'sm, hφA', hρA, hφρA⟩ := exists_baseChange_subring R S₁ S' h g A AS₁ φA₁ hAS₁ab hAS₁sm hφA₁
  obtain ⟨BS', _, φB', ρB, hBS'ab, hBS'sm, hφB', hρB, hφρB⟩ := exists_baseChange_subring R S₁ S' h g' B BS₁ φB₁ hBS₁ab hBS₁sm hφB₁
  obtain ⟨ψA', hψA', hiA'⟩ := exists_isGrpPullback_reduction R I R₀ π hI S' A₀ A i AS' φA' hA hφA'
  obtain ⟨ψB', hψB', hiB'⟩ := exists_isGrpPullback_reduction R I R₀ π hI S' B₀ B j BS' φB' hB hφB'
  have wA' : ψA' ≫ pullback.snd AS'.hom (spMap (Ideal.Quotient.mk (I.comap S'.subtype))) =
      A₀.hom ≫ spMap (iota I π hI S') := hψA'.1.w
  have wB' : ψB' ≫ pullback.snd BS'.hom (spMap (Ideal.Quotient.mk (I.comap S'.subtype))) =
      B₀.hom ≫ spMap (iota I π hI S') := hψB'.1.w
  obtain ⟨pA, hpA, hpAf⟩ := exists_isPullback_reductions R I S₁ S' h AS₁ AS' ρA hρA.1
  obtain ⟨pB, hpB, hpBf⟩ := exists_isPullback_reductions R I S₁ S' h BS₁ BS' ρB hρB.1
  have eι : spMap (iota I π hI S') ≫ spMap (trans I h) = spMap (iota I π hI S₁) := by
    rw [← Spec.map_comp, ← CommRingCat.ofHom_comp, iota_comp_trans]
  have cA : ψA' ≫ pA = ψA := by
    apply pullback.hom_ext
    · rw [Category.assoc, hpAf, ← Category.assoc, ← hiA', Category.assoc, hφρA, hiA]
    · rw [Category.assoc, hpA.w, ← Category.assoc, wA', Category.assoc, eι, wA]
  have cB : ψB' ≫ pB = ψB := by
    apply pullback.hom_ext
    · rw [Category.assoc, hpBf, ← Category.assoc, ← hiB', Category.assoc, hφρB, hiB]
    · rw [Category.assoc, hpB.w, ← Category.assoc, wB', Category.assoc, eι, wB]
  obtain ⟨ψ, hψ₁, hψ₂⟩ := hF S' h hFS _ (pullback.snd AS'.hom _) pA ψA' hpA cA wA'
  let fl := hpB.lift ψ (pullback.snd AS'.hom (spMap (Ideal.Quotient.mk (I.comap S'.subtype))))
    (by rw [hψ₂, hpA.w])
  let fS : (Over.pullback (spMap (Ideal.Quotient.mk (I.comap S'.subtype)))).obj AS' ⟶
      (Over.pullback (spMap (Ideal.Quotient.mk (I.comap S'.subtype)))).obj BS' :=
    Over.homMk fl (hpB.lift_snd _ _ _)
  have key : f₀.left ≫ ψB' = ψA' ≫ fS.left := by
    apply hpB.hom_ext
    · rw [Category.assoc, cB]
      show _ = ψA' ≫ fl ≫ pB
      rw [hpB.lift_fst, hψ₁]
    · rw [Category.assoc, wB', ← Category.assoc, Over.w f₀]
      show _ = ψA' ≫ fl ≫ _
      rw [hpB.lift_snd, wA']

  have : IsSchemeTheoreticallyDominant (spMap (iota I π hI S')) :=
    GlobalTheory.ExtUnique.isSchemeTheoreticallyDominant_spec_of_injective _ (iota_injective I π hI S')
  have := hAS'ab.smooth
  have := hBS'ab.proper
  have : Flat ((Over.pullback (spMap (Ideal.Quotient.mk (I.comap S'.subtype)))).obj AS').hom := by
    show Flat (pullback.snd _ _); infer_instance
  have : IsSeparated ((Over.pullback (spMap (Ideal.Quotient.mk (I.comap S'.subtype)))).obj BS').hom := by
    show IsSeparated (pullback.snd _ _); infer_instance
  have hmon : IsMonHom fS := GlobalTheory.ExtUnique.isMonHom_of_isGrpPullback hψA' hψB' f₀ fS key
  exact ⟨S', iota I π hI S', _, inferInstance, AS', inferInstance, pullback.fst _ _, _, inferInstance, BS',
    inferInstance, pullback.fst _ _, fS, φA', φB', ψA', ψB', hfg', iota_comp_mk I π hI S', hmon,
    isGrpPullback_pullback _ _, isGrpPullback_pullback _ _, hAS'ab, hAS'sm, hBS'ab, hBS'sm, hφA', hφB', hψA',
    hψB', hiA', hiB', key⟩
end GlobalTheory.AbHomDesc
