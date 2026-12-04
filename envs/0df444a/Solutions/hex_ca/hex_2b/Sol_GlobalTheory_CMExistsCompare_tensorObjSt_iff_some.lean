-- Prove2me | solution 1 for GlobalTheory.CMExistsCompare.tensorObjSt_iff_some
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T23:14:37.570856+00:00
-- url     : https://prove2.me/submissions/8c3b231e-646e-4fcf-a68b-e629465fcb1e

import Mathlib
import Definitions.hex_64.hex_0b.Def_Development_AbelianVarietyTheory_Statements_PrincipalLattices_ExistsPrincipalLattice
import Definitions.hex_fb.hex_8d.Def_Development_AbelianVarietyTheory_Statements_PrincipalLattices_PhiNeOne
import Definitions.hex_ab.hex_11.Def_Development_AbelianVarietyTheory_BlockTheory_HeightDefect_TensorObjectExistence
import Definitions.hex_8d.hex_54.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_ExistsPullback
import Definitions.hex_d0.hex_19.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_CubeLBPairingIsoIffWeilPairingCompatibleOverRing
import Definitions.hex_3a.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_ExistsConjAction
import Definitions.hex_4a.hex_45.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_CmDatumFormSqrtNegDPurePeriod
import Definitions.hex_7d.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_CmCurveLieCharacterOfAdjoinGenerator
import Definitions.hex_c0.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_EllPullExistsOAct
import Definitions.hex_ad.hex_15.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_CmCurveBaseChangeComp
import Definitions.hex_e7.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_IsTenBaseChange
import Definitions.hex_02.hex_81.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_HasTypeBaseChange
import Definitions.hex_91.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_ExistsUniqueExtendRingOfIntegersHom
import Definitions.hex_12.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_WeilIsGrpPullbackOfCommute
import Definitions.hex_6b.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsPushEquiv
import Definitions.hex_07.hex_31.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_PolPull
import Definitions.hex_f1.hex_70.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_PushEquivSymmLeft
import Definitions.hex_e5.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsSabCancel
import Definitions.hex_24.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_T2SpacePtsOverOfIsSeparated
import Definitions.hex_df.hex_ae.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_FiniteDimensionalField
import Definitions.hex_72.hex_1b.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsIsDerivAt0NotIsDerivAlong
import Definitions.hex_15.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_UnitOnInjectiveOfCommRing
import Definitions.hex_67.hex_39.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_IsHolToFibPtAndCompFibre
import Definitions.hex_65.hex_99.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_AbelianSchemeLawsWithoutCohomology
import Definitions.hex_cb.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_CmExistsOnOfPointCarriesObject
import Theorems.hex_ad.hex_db.Thm_P2M_GlobalTheory_CMExistsCompare_spMap_comp__38d196b4ea39
import Theorems.hex_85.hex_1e.Thm_GlobalTheory_CMExistsCompare_sab_comp
import Theorems.hex_3b.hex_50.Thm_GlobalTheory_CMExistsCompare_sab_cancel
import Theorems.hex_a5.hex_6c.Thm_GlobalTheory_CMExistsCompare_exists_image
import Theorems.hex_e2.hex_14.Thm_GlobalTheory_CM_EllComp_ellMap_comp
import Theorems.hex_ab.hex_fc.Thm_GlobalTheory_CM_PAT_exists_pullback
import Theorems.hex_af.hex_98.Thm_GlobalTheory_CM_exists_ellMap
import Theorems.hex_57.hex_78.Thm_GlobalTheory_CM_isTen_baseChange
import Theorems.hex_6d.hex_f1.Thm_GlobalTheory_DvrModel_isIntegral
import Theorems.hex_19.hex_f2.Thm_GlobalTheory_IsGradedMap_codRestrict
import Theorems.hex_68.hex_4a.Thm_GlobalTheory_IsGradedMap_comp
import Theorems.hex_5b.hex_cf.Thm_GlobalTheory_IsGradedMap_id
import Theorems.hex_9c.hex_31.Thm_GlobalTheory_LevCover_RepTors_ext
import Theorems.hex_92.hex_5d.Thm_GlobalTheory_LevCover_exists_image
import Theorems.hex_e2.hex_15.Thm_GlobalTheory_LevQuot_SemiTwist_comp
import Theorems.hex_e4.hex_9b.Thm_GlobalTheory_LevelCover_sab_cancel
import Theorems.hex_13.hex_2c.Thm_GlobalTheory_LevelCover_sab_comp
import Theorems.hex_35.hex_34.Thm_GlobalTheory_MemKL_comp
import Theorems.hex_48.hex_00.Thm_GlobalTheory_ObjPull_objPull_of_pol
import Theorems.hex_80.hex_53.Thm_GlobalTheory_Retract_isIntegral
import Theorems.hex_94.hex_0d.Thm_GlobalTheory_SqZero_IsAway_ext
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_UU_CubWeil_comp
import Theorems.hex_e9.hex_35.Thm_GlobalTheory_UU_InK_comp
import Theorems.hex_5e.hex_67.Thm_GlobalTheory_UU_IsCPMap_comp
import Theorems.hex_bc.hex_b1.Thm_GlobalTheory_WeilCube_IsRatio_comp
import Theorems.hex_bf.hex_f7.Thm_GlobalTheory_ZH_RatModel_IsHom_comp
import Theorems.hex_50.hex_08.Thm_GlobalTheory_polBaseChange_holds
import Theorems.hex_84.hex_37.Thm_GlobalTheory_pol_pull
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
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
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.GeometryOfNumbersTheory
open scoped CategoryTheory.Obj
open GlobalTheory GlobalTheory.CM GlobalTheory.IndefiniteRowSideFullHecke.TensorObjectExistence
noncomputable section
open GlobalTheory GlobalTheory.CMExistsCompare
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E}
namespace GlobalTheory.CMExistsCompare
theorem _root_.solution : TensorObjSt ↔ TensorForSomeCurve := by
  refine ⟨fun hA E _ _ _ H D l k hk hD => ?_, fun hB E _ _ _ H D l k hk hD => ?_⟩
  · obtain ⟨K₁, _, hKA, ω, C, ε, h, T, o, hle, hC, hh, hT, hm⟩ := hA E H D l k hk hD
    exact ⟨K₁, inferInstance, inferInstance, ω, C, ε, h, T, K₁, inferInstance, inferInstance, _, _, algebraMap K₁ ℂ, o,
      rfl, fun z hz => ⟨⟨z, hle hz⟩, rfl⟩, hC, hh, hT, hm⟩
  · obtain ⟨M, _, _, ω, C, ε, h, T, K₁, _, _, β, κ, σ₁, o, hκ, hle, hC, hh, ⟨tt⟩, ⟨m⟩⟩ := hB E H D l k hk hD
    obtain ⟨K₂, _, i, hi, hK₂⟩ := exists_image σ₁
    have hKA : KA l ≤ K₂ := fun z hz => (hK₂ z).2 ⟨κ ⟨z, hz⟩, RingHom.congr_fun hκ _⟩
    have hiκ : (IntermediateField.inclusion hKA).toRingHom = i.comp κ := RingHom.ext fun b =>
      Subtype.ext ((RingHom.congr_fun hκ b).symm.trans (RingHom.congr_fun hi (κ b)).symm)
    let f : 𝓞 M →+* 𝓞 K₂ := (i.comp β).codRestrict (integralClosure ℤ K₂).toSubring fun a =>
      (RingOfIntegers.isIntegral a).map (i.comp β).toIntAlgHom
    have hf : (algebraMap (𝓞 K₂) K₂).comp f = i.comp β := RingHom.ext fun _ => rfl
    obtain ⟨C', φ, hφ⟩ := exists_ellMap polBaseChange_holds E H _ ω C _ f
    obtain ⟨T', mT, -⟩ := PAT.exists_pullback E H _ _ (spMap f) T
    obtain ⟨tt', -⟩ := isTen_baseChange E H _ ω C D h T tt _ _ C' f φ T' mT hφ
    obtain ⟨o', ⟨mo⟩⟩ := ObjPull.objPull_of_pol pol_pull E H D l _ _ (baseKA l) (baseKA l) (RingHom.id _) _ _ (spMap κ)
      (spMap (IntermediateField.inclusion hKA).toRingHom) (spMap i) rfl rfl
      (by rw [hiκ, spMap_comp', spMap_comp', RingHom.comp_id]) o
    obtain ⟨n₁, -⟩ := sab_comp m mo.toSABMap rfl
    obtain ⟨n, -⟩ := sab_cancel (g := spMap (algebraMap (𝓞 K₂) K₂)) mT n₁ (by rw [spMap_comp', spMap_comp', hf])
    refine ⟨K₂, inferInstance, hKA, _, C', ε, h, T', o', fun z hz => (hK₂ z).2 (hle z hz), ?_, hh, ⟨tt'⟩, ⟨n⟩⟩
    refine (EllComp.ellMap_comp E H _ ω C _ _ C' f φ hφ).2.1 _ ?_
    rwa [RingHom.comp_assoc, hf, ← RingHom.comp_assoc, hi]
end GlobalTheory.CMExistsCompare
