-- Prove2me | solution 1 for GlobalTheory.AmpUniq.exists_hom_of_ampFrames
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T08:08:25.599562+00:00
-- url     : https://prove2.me/submissions/157a7173-1e3b-4a04-8ad9-34c46d487d97

import Mathlib
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_58.hex_d6.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HeckeKer
import Definitions.hex_66.hex_5a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_RigidSys
import Definitions.hex_6a.hex_f4.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_Splits
import Definitions.hex_42.hex_3e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_GtBaseChangeSt
import Definitions.hex_b4.hex_ee.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ThetaUnifAV
import Definitions.hex_e7.hex_35.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_SabPull
import Definitions.hex_c2.hex_73.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_BCTools
import Definitions.hex_ff.hex_a9.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_LBLocalC
import Definitions.hex_20.hex_61.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_ChartPullbacks_CubePullbacks_CubePull
import Definitions.hex_27.hex_b3.Def_Development_AbelianVarietyTheory_Definitions_ModuliSpaces_TopAmpExists
import Definitions.hex_5e.hex_b6.Def_Development_AbelianVarietyTheory_Statements_SemistableTorsion_ArcFamSt
import Definitions.hex_f7.hex_a5.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_HomExtSt
import Definitions.hex_f5.hex_19.Def_Development_AbelianVarietyTheory_Definitions_ModuliSpaces_FiniteHomogeneousInf
import Definitions.hex_9c.hex_d5.Def_Development_AbelianVarietyTheory_Statements_SemistableTorsion_ImmersedBy
import Definitions.hex_1a.hex_96.Def_Development_AbelianVarietyTheory_Statements_SemistableTorsion_UTorsSt
import Definitions.hex_fa.hex_3f.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_SemistableReduction__SemistableReductionSt_184d2c70c106979e
import Definitions.hex_d2.hex_db.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_IsAmpleLBOfRelAmpleOfIsAffine
import Definitions.hex_33.hex_af.Def_Development_AbelianVarietyTheory_Definitions_ShimuraVarieties_IsOpenOfMemIrreducibleComponentsOfFinite
import Definitions.hex_b3.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_IsIsoNormalizationPullbackOfToIntegralClosure
import Definitions.hex_b1.hex_53.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_FiniteIntegralClosureOfEssFiniteTypeField
import Definitions.hex_66.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_IsIsoStalkMapOfFlatOfSurjectiveOnStalks
import Definitions.hex_ba.hex_80.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsUniqueLiftOfDensePart
import Definitions.hex_40.hex_29.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsSabMapIdOfCommonGeneric
import Definitions.hex_71.hex_31.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_IsIsoOfDensePartOfIsIntegral
import Definitions.hex_e5.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsSabCancel
import Definitions.hex_e3.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ThetaLevelObjectDescendsFgSubfield
import Definitions.hex_62.hex_24.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsSiegelObjectOfDescendedData
import Definitions.hex_08.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsProjectiveModel
import Definitions.hex_ab.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_LocallyQuasiFiniteOfTrivialOnFibres
import Definitions.hex_83.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_LineBundleIsoOfAmpleDeterminantFramesStatement
import Definitions.hex_85.hex_58.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsHomBirationalModelsAmpleFrames
import Theorems.hex_e7.hex_01.Thm_GlobalTheory_AmpUniq_isLocallyNoetherian_of_isPreimmersion
import Theorems.hex_33.hex_81.Thm_GlobalTheory_AmpUniq_isPreimmersion_of_comp
import Theorems.hex_d0.hex_69.Thm_GlobalTheory_AmpUniq_flat_of_isPreimmersion
import Theorems.hex_97.hex_f4.Thm_GlobalTheory_AmpUniq_isFinite_fst
import Theorems.hex_bc.hex_b0.Thm_GlobalTheory_AmpUniq_isFinite_fromNormalization_graph
import Theorems.hex_a9.hex_ac.Thm_GlobalTheory_AmpUniq_genericPoints_subset_abLocus
import Theorems.hex_71.hex_b8.Thm_GlobalTheory_AbLaw_CechOne_kerEquiv_val
import Theorems.hex_1f.hex_29.Thm_GlobalTheory_AbLaw_SecOnR_baseChangeEquiv_tmul
import Theorems.hex_90.hex_7a.Thm_GlobalTheory_AbLaw_cechLBBaseChangeIso_hom
import Theorems.hex_5e.hex_69.Thm_GlobalTheory_Descent_freeIso_hom
import Theorems.hex_9f.hex_37.Thm_GlobalTheory_DvrModel_isLocallyNoetherian
import Theorems.hex_89.hex_11.Thm_GlobalTheory_GaloisDescent_contract_smul
import Theorems.hex_c2.hex_b8.Thm_GlobalTheory_GaloisDescent_mem_rationalPart
import Theorems.hex_55.hex_0e.Thm_GlobalTheory_GaloisDescent_quotientEquivOfMapEq_tmul
import Theorems.hex_42.hex_a7.Thm_GlobalTheory_GaloisDescent_rationalPart_baseChange
import Theorems.hex_47.hex_c7.Thm_GlobalTheory_GaloisDescent_twist_id
import Theorems.hex_64.hex_27.Thm_GlobalTheory_GrSum_map_of
import Theorems.hex_f8.hex_c6.Thm_GlobalTheory_KuennethOne_appLE_rs
import Theorems.hex_1e.hex_6f.Thm_GlobalTheory_KuennethOne_rs_appLE
import Theorems.hex_58.hex_09.Thm_GlobalTheory_KuennethOne_rs_rs
import Theorems.hex_d5.hex_c5.Thm_GlobalTheory_KuennethOne_rs_self
import Theorems.hex_a6.hex_ec.Thm_GlobalTheory_LB_pullbackIso_hom
import Theorems.hex_56.hex_c3.Thm_GlobalTheory_ObjMaps_exists_sab_cancel
import Theorems.hex_2d.hex_a3.Thm_GlobalTheory_ObjMaps_exists_sab_comp
import Theorems.hex_d7.hex_e1.Thm_GlobalTheory_ProjSpace_gradedMap_apply
import Theorems.hex_a0.hex_d7.Thm_GlobalTheory_QCoh_Qcqs_appLinearBase_apply
import Theorems.hex_f3.hex_c6.Thm_GlobalTheory_QCoh_germLinear_apply
import Theorems.hex_45.hex_23.Thm_GlobalTheory_QCoh_homAppLinear_apply
import Theorems.hex_7d.hex_4e.Thm_GlobalTheory_QCoh_resBasicOpen_apply
import Theorems.hex_1b.hex_0a.Thm_GlobalTheory_QCoh_resLinear_apply
import Theorems.hex_20.hex_3d.Thm_GlobalTheory_SqZero_IsAway_lift
import Theorems.hex_da.hex_ba.Thm_GlobalTheory_SqZero_ptsMap_apply
import Theorems.hex_32.hex_93.Thm_GlobalTheory_T_lineBundleIso_of_ampleDeterminantFrames
import Theorems.hex_b0.hex_06.Thm_GlobalTheory_ThetaDescent_isProper_of_isProjOver
import Theorems.hex_29.hex_73.Thm_GlobalTheory_UU_mem_kSubgroup
import Theorems.hex_74.hex_24.Thm_GlobalTheory_WeierstrassCurve_affineMap_affineX
import Theorems.hex_0a.hex_35.Thm_GlobalTheory_WeierstrassCurve_affineMap_affineY
import Theorems.hex_98.hex_04.Thm_GlobalTheory_WeierstrassCurve_affineMap_algebraMap
import Theorems.hex_24.hex_29.Thm_GlobalTheory_WeierstrassCurve_originMap_algebraMap
import Theorems.hex_91.hex_17.Thm_GlobalTheory_WeierstrassCurve_originMap_originW
import Theorems.hex_f1.hex_d7.Thm_GlobalTheory_WeierstrassCurve_originMap_originZ
import Theorems.hex_1a.hex_63.Thm_GlobalTheory_Wick_dividedContraction_one
import Theorems.hex_63.hex_fc.Thm_GlobalTheory_existsUnique_lift_of_densePart
import Theorems.hex_5c.hex_b2.Thm_GlobalTheory_exists_sabMap_id_of_common_generic
import Theorems.hex_b5.hex_e6.Thm_GlobalTheory_flat_normalization
import Theorems.hex_79.hex_b7.Thm_GlobalTheory_isIso_stalkMap_of_flat_of_surjectiveOnStalks
import Theorems.hex_7f.hex_a6.Thm_GlobalTheory_laurentEval_single
import Theorems.hex_8e.hex_d0.Thm_GlobalTheory_locCubeMap_app_toLocCube
import Theorems.hex_86.hex_4e.Thm_GlobalTheory_locCubeMap_id
import Theorems.hex_6c.hex_2a.Thm_GlobalTheory_powFn_powSecMk
import Theorems.hex_ae.hex_7f.Thm_GlobalTheory_powFn_secCast
import Theorems.hex_e8.hex_e6.Thm_GlobalTheory_powFn_secMul
import Theorems.hex_af.hex_71.Thm_GlobalTheory_powFn_secOfFn
import Theorems.hex_d2.hex_d2.Thm_GlobalTheory_powFn_secPow
import Theorems.hex_90.hex_70.Thm_GlobalTheory_restrictPoints_val
import Theorems.hex_73.hex_57.Thm_GlobalTheory_torusCoord_apply
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_e4.hex_fe.Thm_P2M_GlobalTheory_normal_domain_height_one__5612c3bf64ed
import Theorems.hex_8b.hex_1d.Thm_P2M_GlobalTheory_pic_groupAlgebra_of_isIntegrallyClosed__4f9bdb8fe068
import Theorems.hex_46.hex_eb.Thm_P2M_UpperTheory_Reformulated_B_Qk17_isPrecomplete_finite_module__f12f74bf6019
import Theorems.hex_1d.hex_07.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_sabPull
import Theorems.hex_90.hex_30.Thm_ReciprocityTheory_ChartRestriction_G_Out_CubePf_cubePull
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
attribute [local simp] GlobalTheory.GaloisDescent.contract_smul
attribute [local simp] GlobalTheory.GaloisDescent.mem_rationalPart
attribute [local simp] GlobalTheory.GaloisDescent.quotientEquivOfMapEq_tmul
attribute [local simp] GlobalTheory.GaloisDescent.rationalPart_baseChange
attribute [local simp] GlobalTheory.GaloisDescent.twist_id
attribute [local simp] GlobalTheory.GrSum.map_of
attribute [local simp] GlobalTheory.KuennethOne.appLE_rs
attribute [local simp] GlobalTheory.KuennethOne.rs_appLE
attribute [local simp] GlobalTheory.KuennethOne.rs_rs
attribute [local simp] GlobalTheory.KuennethOne.rs_self
attribute [local simp] GlobalTheory.LB.pullbackIso_hom
attribute [local simp] GlobalTheory.ProjSpace.gradedMap_apply
attribute [local simp] GlobalTheory.QCoh.Qcqs.appLinearBase_apply
attribute [local simp] GlobalTheory.QCoh.germLinear_apply
attribute [local simp] GlobalTheory.QCoh.homAppLinear_apply
attribute [local simp] GlobalTheory.QCoh.resBasicOpen_apply
attribute [local simp] GlobalTheory.QCoh.resLinear_apply
attribute [local simp] GlobalTheory.SqZero.ptsMap_apply
attribute [local simp] GlobalTheory.UU.mem_kSubgroup
attribute [local simp] GlobalTheory.WeierstrassCurve.affineMap_affineX
attribute [local simp] GlobalTheory.WeierstrassCurve.affineMap_affineY
attribute [local simp] GlobalTheory.WeierstrassCurve.affineMap_algebraMap
attribute [local simp] GlobalTheory.WeierstrassCurve.originMap_algebraMap
attribute [local simp] GlobalTheory.WeierstrassCurve.originMap_originW
attribute [local simp] GlobalTheory.WeierstrassCurve.originMap_originZ
attribute [local simp] GlobalTheory.Wick.dividedContraction_one
attribute [local simp] GlobalTheory.laurentEval_single
attribute [local simp] GlobalTheory.locCubeMap_app_toLocCube
attribute [local simp] GlobalTheory.locCubeMap_id
attribute [local simp] GlobalTheory.powFn_powSecMk
attribute [local simp] GlobalTheory.powFn_secCast
attribute [local simp] GlobalTheory.powFn_secMul
attribute [local simp] GlobalTheory.powFn_secOfFn
attribute [local simp] GlobalTheory.powFn_secPow
attribute [local simp] GlobalTheory.restrictPoints_val
attribute [local simp] GlobalTheory.torusCoord_apply



set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj TensorProduct Pointwise
open GlobalTheory.Models GlobalTheory.ZM
open GlobalTheory GlobalTheory.AmpUniq
namespace GlobalTheory.AmpUniq
theorem _root_.solution : GlobalTheory.LN.HomExtSt → ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : Host E) (R : Type) [CommRing R] (Z₁ Z₂ W : Scheme.{0}) (s₁ : Z₁ ⟶ Sp R) (s₂ : Z₂ ⟶ Sp R) (t₁ : SAB H Z₁) (t₂ : SAB H Z₂) (tW : SAB H W) (j : W ⟶ Z₁) (j' : W ⟶ Z₂) (_ : SABMap tW t₁ j) (_ : SABMap tW t₂ j') (N : ℕ) (A₁ : GlobalTheory.LN.AmpFrames t₁.G t₁.PP.L N) (A₂ : GlobalTheory.LN.AmpFrames t₂.G t₂.PP.L N), IsDedekindDomain R → CharZero R → Algebra.FiniteType ℤ R → Geo.Tor.IsNormalScheme Z₁ → IsProjOver s₁ → IsProjOver s₂ → Flat s₁ → IsPreimmersion j → Flat j → IsDominant j → QuasiCompact j → IsPreimmersion j' → Flat j' → IsDominant j' → QuasiCompact j' → IsProper tW.G.hom → j ≫ s₁ = j' ≫ s₂ → A₁.r = A₂.r → A₁.s = A₂.s → ∃ ρ : Z₁ ⟶ Z₂, j ≫ ρ = j' := by
  intro hE E _ _ _ H R _ Z₁ Z₂ W s₁ s₂ t₁ t₂ tW j j' m₁ m₂ N A₁ A₂ _ _ _ hn hp₁ hp₂ _ _ _ _ _ _ _ _ _ _ w hr hs
  have := GlobalTheory.ThetaDescent.isProper_of_isProjOver hp₁
  have := GlobalTheory.ThetaDescent.isProper_of_isProjOver hp₂
  have : IsLocallyNoetherian Z₁ := LocallyOfFiniteType.isLocallyNoetherian s₁
  have := GlobalTheory.IsNormalScheme.of_pred hn
  have := isIso_stalkMap_of_flat_of_surjectiveOnStalks j
  have : GlobalTheory.IsNormalScheme W := GlobalTheory.IsNormalScheme.of_isIso_stalkMap j
  have : IsLocallyNoetherian W := isLocallyNoetherian_of_isPreimmersion j
  let f : W ⟶ pullback s₁ s₂ := pullback.lift j j' w
  have hf₁ : f ≫ pullback.fst s₁ s₂ = j := pullback.lift_fst _ _ _
  have hf₂ : f ≫ pullback.snd s₁ s₂ = j' := pullback.lift_snd _ _ _
  have : IsPreimmersion (f ≫ pullback.fst s₁ s₂) := hf₁ ▸ inferInstance
  have : QuasiCompact (f ≫ pullback.fst s₁ s₂) := hf₁ ▸ inferInstance
  have : IsPreimmersion f := isPreimmersion_of_comp f (pullback.fst s₁ s₂)
  have : QuasiCompact f := .of_comp f (pullback.fst s₁ s₂)
  have : Flat (f ≫ pullback.fst s₁ s₂ ≫ s₁) := by
    rw [reassoc_of% hf₁]; infer_instance
  have : IsFinite f.fromNormalization := isFinite_fromNormalization_graph f (pullback.fst s₁ s₂ ≫ s₁)
  let u := f.toNormalization
  let p₁ := f.fromNormalization ≫ pullback.fst s₁ s₂
  let p₂ := f.fromNormalization ≫ pullback.snd s₁ s₂
  have hu₁ : u ≫ p₁ = j := by simp [u, p₁, hf₁]
  have hu₂ : u ≫ p₂ = j' := by simp [u, p₂, hf₂]
  have : IsPreimmersion (u ≫ p₁) := hu₁ ▸ inferInstance
  have : IsPreimmersion u := isPreimmersion_of_comp u p₁
  have : Flat u := flat_of_isPreimmersion u
  have hZ := GlobalTheory.IsNormalScheme.pred f.normalization
  have : IsLocallyNoetherian f.normalization := LocallyOfFiniteType.isLocallyNoetherian p₁
  let z₀ : Sp R ⟶ Sp ℤ := spMap (algebraMap ℤ R)
  have : LocallyOfFiniteType z₀ :=
    (HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)).2 (RingHom.finiteType_algebraMap.2 ‹_›)
  have : Flat z₀ := Flat.SpecMap_iff.2 (RingHom.flat_algebraMap_iff.2 inferInstance)
  have : Flat (f.toNormalization ≫ p₁ ≫ s₁) := by
    rw [reassoc_of% hu₁]; infer_instance
  have : Flat (p₁ ≫ s₁) := flat_normalization f (p₁ ≫ s₁)
  obtain ⟨_, _, _, _, _, n₁, -⟩ := sabPull Out.CubePf.cubePull p₁ t₁
  obtain ⟨_, _, _, _, _, n₂, -⟩ := sabPull Out.CubePf.cubePull p₂ t₂
  obtain ⟨a₁, -⟩ := ObjMaps.exists_sab_cancel n₁ (hu₁ ▸ m₁ : SABMap tW t₁ (u ≫ p₁))
  obtain ⟨a₂, -⟩ := ObjMaps.exists_sab_cancel n₂ (hu₂ ▸ m₂ : SABMap tW t₂ (u ≫ p₂))
  obtain ⟨b, -⟩ := GlobalTheory.exists_sabMap_id_of_common_generic hE E H _ W u
    ⟨hZ, (p₁ ≫ s₁) ≫ z₀, inferInstance, inferInstance⟩ inferInstance inferInstance inferInstance inferInstance
    tW _ _ a₁ a₂ inferInstance
  obtain ⟨n₂', -⟩ := ObjMaps.exists_sab_comp n₂ b
  rw [Category.id_comp] at n₂'
  have hA := GlobalTheory.T.lineBundleIso_of_ampleDeterminantFrames E H _ Z₁ Z₂ ((p₁ ≫ s₁) ≫ z₀) _ t₁ t₂ p₁ p₂ n₁ n₂' N A₁ A₂ hZ inferInstance
    (genericPoints_subset_abLocus u a₁.cart.1) hr hs
  have : IsFinite p₁ := isFinite_fst s₁ s₂ f.fromNormalization A₁.isLB A₂.isLB A₂.ample hA
  obtain ⟨h, ⟨h₁, -⟩, -⟩ := existsUnique_lift_of_densePart Z₁ W Z₁ f.normalization j hn inferInstance inferInstance
    inferInstance inferInstance p₁ (𝟙 _) u inferInstance (by rw [hu₁, Category.comp_id])
  exact ⟨h ≫ p₂, by rw [reassoc_of% h₁, hu₂]⟩
end GlobalTheory.AmpUniq
