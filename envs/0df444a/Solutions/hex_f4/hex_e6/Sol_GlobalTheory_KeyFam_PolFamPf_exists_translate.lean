-- Prove2me | solution 1 for GlobalTheory.KeyFam.PolFamPf.exists_translate
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T07:21:57.06534+00:00
-- url     : https://prove2.me/submissions/2d921a47-7cf1-408c-a4ab-0c8542d88b45

import Mathlib
import Definitions.hex_2f.hex_39.Def_Development_AbelianVarietyTheory_Definitions_KeyFormula_GeomIntSelf
import Definitions.hex_b3.hex_b9.Def_Development_AbelianVarietyTheory_Statements_FundamentalDomains_AtOfNumberField
import Definitions.hex_01.hex_70.Def_Development_AbelianVarietyTheory_Statements_ThetaLevelCharacters_MemThetaLevelCharDimZero
import Definitions.hex_c7.hex_08.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ValCalc
import Definitions.hex_ff.hex_a9.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_LBLocalC
import Definitions.hex_c6.hex_be.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_IsAbelianSchemeThick
import Definitions.hex_23.hex_11.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsAlgHomOfFiniteTypeOfIsAlgClosed
import Definitions.hex_f1.hex_70.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsIsAffineOpenLeOfIsQProjOver
import Definitions.hex_ee.hex_75.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_ExistsKeyPBRing
import Definitions.hex_7e.hex_68.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_StalkOfAppLEEq
import Definitions.hex_45.hex_8e.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_SqOfCalculus
import Definitions.hex_3f.hex_29.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_ExistsPointOfPerLev
import Definitions.hex_73.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_ExistsPerLev
import Definitions.hex_52.hex_fe.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_ExistsTwoTorsionTranslateSameLambdaBundleStatement
import Definitions.hex_19.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_PotentiallyKnownOfSameLambdaBundleStatement
import Definitions.hex_bf.hex_25.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_LiftIdempotentEqOfSameComplexComponentStatement
import Definitions.hex_4b.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_GeomIntegralOfEtaleFaithfullyFlatCoverStatement
import Definitions.hex_08.hex_83.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_SiegelFamilyStandardLevelPointsSameComponentStatement
import Definitions.hex_d3.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_ExistsSiegelFamilyOverNumberFieldStatement
import Definitions.hex_2e.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_ExistsNumberFieldPointSiegelFamilyKnownValueStatement
import Definitions.hex_ef.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_ExistsSymmetricSqrtPrincipalSiegelFiniteEtaleStatement
import Definitions.hex_9b.hex_16.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_ExistsRigidTranslatePrincipalPolarisationOrderTwStatement
import Definitions.hex_71.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_PolarizedFamilyOfThetaUniformization
import Theorems.hex_8a.hex_e7.Thm_GlobalTheory_KeyFam_PolFamPf_exists_polPB
import Theorems.hex_e0.hex_9f.Thm_GlobalTheory_KeyFam_PolFamPf_lbIso_drop
import Theorems.hex_57.hex_e8.Thm_GlobalTheory_AbLaw_CubeGen_TrivAt_comp
import Theorems.hex_d0.hex_a1.Thm_GlobalTheory_AbelianExp_HolOn_comp
import Theorems.hex_b4.hex_77.Thm_GlobalTheory_AddLaw_Proportional_symm
import Theorems.hex_77.hex_1d.Thm_GlobalTheory_ComplexPointsGroup_IsContFamily_comp
import Theorems.hex_50.hex_22.Thm_GlobalTheory_DedekindExt_Agree_comp
import Theorems.hex_52.hex_71.Thm_GlobalTheory_GenSpread_lbIso_pull_comp
import Theorems.hex_10.hex_54.Thm_GlobalTheory_GenericFreeness_HasBasisAway_trans
import Theorems.hex_04.hex_8f.Thm_GlobalTheory_HasQExpansion_congr
import Theorems.hex_25.hex_3e.Thm_GlobalTheory_IsAdicFamily_comp
import Theorems.hex_d4.hex_fc.Thm_GlobalTheory_IsAlgebraicIn_comp
import Theorems.hex_68.hex_4a.Thm_GlobalTheory_IsGradedMap_comp
import Theorems.hex_e0.hex_3d.Thm_GlobalTheory_IsRigFrame_comp
import Theorems.hex_ec.hex_67.Thm_GlobalTheory_IsSiegel_mk
import Theorems.hex_4f.hex_48.Thm_GlobalTheory_KeyFam_LamIs_comp
import Theorems.hex_d0.hex_ee.Thm_GlobalTheory_KeyFam_SameLam_IsProd_comp
import Theorems.hex_a2.hex_d2.Thm_GlobalTheory_KeyFam_SameLam_exists_polPB
import Theorems.hex_4d.hex_2d.Thm_GlobalTheory_KeyFam_sqOf_calculus
import Theorems.hex_25.hex_17.Thm_GlobalTheory_LevelTheta_Above_comp
import Theorems.hex_b9.hex_20.Thm_GlobalTheory_LevelTheta_lbIso_pull_comp
import Theorems.hex_f2.hex_97.Thm_GlobalTheory_LocLift_IsExp_comp
import Theorems.hex_35.hex_34.Thm_GlobalTheory_MemKL_comp
import Theorems.hex_b5.hex_44.Thm_GlobalTheory_MulPull_HasGen_inv
import Theorems.hex_ed.hex_b0.Thm_GlobalTheory_PerfectPairing_Val_comp
import Theorems.hex_53.hex_87.Thm_GlobalTheory_PowUnif_IsHolFamily_comp
import Theorems.hex_55.hex_91.Thm_GlobalTheory_RelExp_HolAt_comp
import Theorems.hex_a5.hex_aa.Thm_GlobalTheory_RelExp_HolAt_congr
import Theorems.hex_ac.hex_5b.Thm_GlobalTheory_RelExp_HolAt_inv
import Theorems.hex_cf.hex_35.Thm_GlobalTheory_RepUniq_Frame_comp
import Theorems.hex_6d.hex_ab.Thm_GlobalTheory_RepUniq_Same_comp
import Theorems.hex_13.hex_6f.Thm_GlobalTheory_RepUniq_Same_symm
import Theorems.hex_3a.hex_3b.Thm_GlobalTheory_SiegelNearby_exists_polPB
import Theorems.hex_d2.hex_84.Thm_GlobalTheory_SiegelPointUnique_TriplePB_comp
import Theorems.hex_b0.hex_1c.Thm_GlobalTheory_SimilUnit_IsVal_inv
import Theorems.hex_85.hex_b3.Thm_GlobalTheory_TUniq_Compat_comp
import Theorems.hex_73.hex_34.Thm_GlobalTheory_TUniq_GeoGood_symm
import Theorems.hex_81.hex_92.Thm_GlobalTheory_T_exists_rigidTranslate_principalPolarisation_order_two
import Theorems.hex_14.hex_cd.Thm_GlobalTheory_T_exists_twoTorsion_translate_same_lambdaBundle
import Theorems.hex_6f.hex_f9.Thm_GlobalTheory_ThetaAffineGlue_IsMap_comp
import Theorems.hex_7b.hex_0a.Thm_GlobalTheory_ThetaCocycle_PullsBack_comp
import Theorems.hex_96.hex_c1.Thm_GlobalTheory_TrivSubscheme_LocTrivOver_comp
import Theorems.hex_b3.hex_33.Thm_GlobalTheory_TrivSubscheme_TrivOver_comp
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_UU_CubWeil_comp
import Theorems.hex_e9.hex_35.Thm_GlobalTheory_UU_InK_comp
import Theorems.hex_5e.hex_67.Thm_GlobalTheory_UU_IsCPMap_comp
import Theorems.hex_f5.hex_be.Thm_GlobalTheory_UU_IsWt_inv
import Theorems.hex_6a.hex_cf.Thm_GlobalTheory_UU_TorusCompat_trans
import Theorems.hex_bc.hex_b1.Thm_GlobalTheory_WeilCube_IsRatio_comp
import Theorems.hex_5c.hex_68.Thm_GlobalTheory_WeilMul_CommV_congr
import Theorems.hex_bf.hex_f7.Thm_GlobalTheory_ZH_RatModel_IsHom_comp
import Theorems.hex_4f.hex_ed.Thm_GlobalTheory_ZM_NearBuild_FibData_comp
import Theorems.hex_b5.hex_66.Thm_GlobalTheory_ZM_SiegPull_lbIso_pull_comp
import Theorems.hex_0c.hex_17.Thm_GlobalTheory_ZM_TMap_comp
import Theorems.hex_06.hex_95.Thm_GlobalTheory_ZM_UnivProp_TBy_comp
import Theorems.hex_df.hex_96.Thm_GlobalTheory_ZM_lbIso_pull_comp
import Theorems.hex_00.hex_3e.Thm_GlobalTheory_ZV_ActsBy_comp
import Theorems.hex_cf.hex_29.Thm_P2M_GlobalTheory_exists_algEquiv_pi_henselianLocalRing__cbd881570b99
import Theorems.hex_84.hex_07.Thm_P2M_GlobalTheory_exists_baseChange_surjective_of_dense__a932f7bbd364
import Theorems.hex_ee.hex_18.Thm_P2M_GlobalTheory_exists_etale_lift_of_etale__a24e3223580a
import Theorems.hex_25.hex_b4.Thm_P2M_GlobalTheory_exists_etale_lift_of_isSeparable__dcb8f7dde308
import Theorems.hex_b7.hex_f0.Thm_P2M_GlobalTheory_exists_free_tensor_of_isUnit__5f2cbf569555
import Theorems.hex_64.hex_cf.Thm_P2M_GlobalTheory_exists_pow_smul_mem_range_of_surjective_baseChange__8fa7102229f8
import Theorems.hex_e9.hex_d1.Thm_P2M_GlobalTheory_flat_spanBaseChange_inf_subspace__a8d93c9fa254
import Theorems.hex_53.hex_30.Thm_P2M_GlobalTheory_generic_freeness__a4725f454720
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_e4.hex_fe.Thm_P2M_GlobalTheory_normal_domain_height_one__5612c3bf64ed
import Theorems.hex_8b.hex_1d.Thm_P2M_GlobalTheory_pic_groupAlgebra_of_isIntegrallyClosed__4f9bdb8fe068
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_c0.hex_42.Thm_ReciprocityTheory_ChartRestriction_G_DVR_linComb_isLB
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr
import Theorems.hex_ca.hex_11.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_chartPull
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_58.hex_e5.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_isGrpPullback_of_iso
import Theorems.hex_9f.hex_68.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_pull_isLB
import Theorems.hex_96.hex_23.Thm_ReciprocityTheory_ChartRestriction_G_H1_SquareUnits_UnitAt_congr


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj TensorProduct
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.KeyPow GlobalTheory.KeyFam GlobalTheory.ZM GlobalTheory.AbLaw
open GlobalTheory GlobalTheory.KeyFam GlobalTheory.KeyFam.PolFamPf
open GlobalTheory.ZM.SiegPull GlobalTheory.CoordToExt
namespace GlobalTheory.KeyFam.PolFamPf
theorem _root_.solution (hL : Out.Laws) {h k : ℕ} {o : Type} [CommRing o] {ζ : o} {S : Scheme.{0}} {s : S ⟶ Sp o}
    (c : SiegPre h k ζ s) {R : Type} [CommRing R] (f : Sp R ⟶ S) (Q : Out.PolAV (Sp R)) (φ : Q.A.left ⟶ c.A.left)
    (hQ : SqOf Q c f φ) (hT : TorsConst Q.A 2) (x : Sp ℂ ⟶ Sp R) (P : Out.PolAV (Sp ℂ)) (χ : P.A.left ⟶ c.A.left)
    (hP : SqOf P c (x ≫ f) χ) :
    ∃ (Q' : Out.PolAV (Sp R)) (φ' : Q'.A.left ⟶ c.A.left) (ψ : P.A.left ⟶ Q'.A.left),
      SqOf Q' c f φ' ∧ PolPB P Q' x ψ := by
  obtain ⟨P₁, π, hπ⟩ := exists_polPB hL.polBaseChange x Q
  have h₁ := (sqOf_calculus h k o ζ S (Sp R) (Sp ℂ) s c f).1 x Q P₁ φ π hQ hπ
  obtain ⟨e, he, -, hl⟩ := (sqOf_calculus h k o ζ S (Sp ℂ) (Sp ℂ) s c (x ≫ f)).2.1 P₁ P _ _ h₁ hP
  obtain ⟨t₁, ht₁, hi⟩ := GlobalTheory.T.exists_twoTorsion_translate_same_lambdaBundle hL ℂ P₁ P e he hl
  obtain ⟨t, ht, hy⟩ := hT ℂ _ (pushHom hπ.1 _ t₁) (by rw [← map_pow, ht₁, map_one])
  obtain ⟨Q', e', he', hg', hl', hi'⟩ := GlobalTheory.T.exists_rigidTranslate_principalPolarisation_order_two hL R Q t ht
  have hy' : t₁.left ≫ π = x ≫ t.left := by
    refine (congrArg (fun q => q.left) hy).trans ?_
    refine congrArg (· ≫ t.left) ?_
    exact (Category.comp_id _).symm.trans ((Over.w (toUnit (Over.mk ((𝟙_ (Over (Sp ℂ))).hom ≫ x)))).trans
      (Category.id_comp _))
  have : IsMonHom e'.symm.hom := inferInstanceAs (IsMonHom e'.inv)
  have gp₀ : IsGrpPullback P.A Q.A x (e.hom.left ≫ π) :=
    ((isGrpPullback_of_iso e).comp hπ.1).congr (Category.id_comp _) rfl
  have gp : IsGrpPullback P.A Q'.A x ((e.hom.left ≫ π) ≫ e'.inv.left) :=
    (gp₀.comp (isGrpPullback_of_iso e'.symm)).congr (Category.comp_id _) rfl
  have ee : ((e.hom.left ≫ π) ≫ e'.inv.left) ≫ e'.hom.left = e.hom.left ≫ π := by
    rw [Category.assoc, ← Over.comp_left, e'.inv_hom_id, Over.id_left, Category.comp_id]
  refine ⟨Q', _, (e.hom.left ≫ π) ≫ e'.inv.left,
    (sqOf_calculus h k o ζ S (Sp R) (Sp R) s c f).2.2 Q Q' φ e' he' hg' hl' hQ, gp,
    hP.2.1.trans (hg'.trans hQ.2.1).symm, ?_⟩
  have k₁ := LBIso.trans P.isLB (pull_isLB P₁.isLB _) (pull_isLB Q.isLB _) hi
    (GlobalTheory.ZM.SiegPull.lbIso_pull_comp hπ.2.2 (e.hom ≫ ((toUnit P₁.A ≫ t₁) * 𝟙 P₁.A)).left)
  have k₂ := LBIso.chartPull (Geo.Tor.chartPullPull Q'.L _ ((e.hom.left ≫ π) ≫ e'.inv.left) rfl)
    (chartPullSame Q.L _ _ _ ((e.hom.left ≫ π) ≫ e'.inv.left) fun _ => rfl) hi'
  have k₃ := lbIso_drop Q.isLB P.A.hom (x ≫ t.left) ((e.hom ≫ ((toUnit P₁.A ≫ t₁) * 𝟙 P₁.A)).left ≫ π)
    (fun i => ((e.hom.left ≫ π) ≫ e'.inv.left) ≫
      (![(e'.hom ≫ ((toUnit Q.A ≫ t) * 𝟙 Q.A)).left, (toUnit Q'.A ≫ t).left] : Fin 2 → _) i) ?_ ?_
  · exact LBIso.trans P.isLB (pull_isLB Q.isLB _) (pull_isLB Q'.isLB _) k₁
      (LBIso.trans (pull_isLB Q'.isLB _) (DVR.linComb_isLB _ Q.isLB _ _) (pull_isLB Q.isLB _) k₂ k₃).symm
  · show _ ≫ (e'.hom.left ≫ ((toUnit Q.A ≫ t) * 𝟙 Q.A).left) = (e.hom.left ≫ _) ≫ π
    rw [← Category.assoc, ee, Category.assoc, Category.assoc]
    refine congrArg (e.hom.left ≫ ·) ?_
    let ρ : Over.mk (P₁.A.hom ≫ x) ⟶ Q.A := Over.homMk π hπ.1.1.w
    refine Eq.trans ?_ (hπ.1.2 P₁.A (toUnit P₁.A ≫ t₁) (𝟙 _) (ρ ≫ toUnit _ ≫ t) (ρ ≫ 𝟙 _) ?_
      ((Category.comp_id _).trans (Category.id_comp _).symm))
    · exact congrArg (fun f => f.left) (MonObj.comp_mul ρ (toUnit _ ≫ t) (𝟙 _))
    · show π ≫ Q.A.hom ≫ t.left = (P₁.A.hom ≫ t₁.left) ≫ π
      rw [Category.assoc, hy', ← Category.assoc, hπ.1.1.w, Category.assoc]
  · show _ ≫ Q'.A.hom ≫ t.left = P.A.hom ≫ x ≫ t.left
    rw [← Category.assoc, gp.1.w, Category.assoc]
end GlobalTheory.KeyFam.PolFamPf
