-- Prove2me | solution 1 for GlobalTheory.ModelSum.HasModel.sum
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T06:13:31.477664+00:00
-- url     : https://prove2.me/submissions/de620a00-9185-429f-836f-5d02299031ab

import Mathlib
import Definitions.hex_66.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_IsIsoStalkMapOfFlatOfSurjectiveOnStalks
import Definitions.hex_e5.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsSabCancel
import Definitions.hex_23.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_IsProjOverCompOfIsClosedImmersion
import Definitions.hex_e7.hex_35.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_SabPull
import Definitions.hex_c5.hex_88.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_AmplePt
import Definitions.hex_20.hex_61.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_ChartPullbacks_CubePullbacks_CubePull
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_c7.hex_08.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ValCalc
import Definitions.hex_00.hex_70.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_OneArc
import Definitions.hex_71.hex_4d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_AbProj
import Definitions.hex_42.hex_3e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_GtBaseChangeSt
import Definitions.hex_27.hex_b3.Def_Development_AbelianVarietyTheory_Definitions_ModuliSpaces_TopAmpExists
import Definitions.hex_f5.hex_19.Def_Development_AbelianVarietyTheory_Definitions_ModuliSpaces_FiniteHomogeneousInf
import Definitions.hex_1a.hex_26.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_HasFramesOfAmpFrames
import Definitions.hex_9d.hex_39.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsSectionPowerTransportCartesianSquareStatement
import Definitions.hex_9d.hex_de.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_TransitionFramesPushOpenImmersionImageStatement
import Definitions.hex_7a.hex_07.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_HasFramesDisjointUnionCechDataStatement
import Definitions.hex_fa.hex_25.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_IsAmpleCechLineBundleDisjointUnionPushforwardStatement
import Definitions.hex_45.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_HasTransitionCompatibleFramesOfNoCompleteDVRPoinStatement
import Definitions.hex_52.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_PulledSectionsFormBasisIdOfPulledSectionsFormBasStatement
import Definitions.hex_43.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_CardPulledSectionsFormBasisEqPowDimStatement
import Definitions.hex_6c.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_CardBasisPolarisationPowerZeroEqOneStatement
import Definitions.hex_bc.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_AbelianLocusIsOpenOfOpenImmersionCoverStatement
import Definitions.hex_f1.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_FibresSplitOfOpenImmersionCoverStatement
import Definitions.hex_0c.hex_51.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_HasFibrewiseThetaOfOpenImmersionCoverStatement
import Definitions.hex_d9.hex_81.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_IsQProjOverOfIsComplOpenImmersionsStatement
import Definitions.hex_06.hex_29.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsCompleteDVRPointGenericPointStatement
import Definitions.hex_8e.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsAbelianTripleGlueTwoOpenImmersionsStatement
import Definitions.hex_20.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_GenericPointsOpenIntegralCover
import Theorems.hex_61.hex_39.Thm_GlobalTheory_ModelSum_range_desc
import Theorems.hex_a8.hex_51.Thm_GlobalTheory_ModelSum_isOpenImmersion_desc
import Theorems.hex_e5.hex_44.Thm_GlobalTheory_ModelSum_isOpenImmersion_map
import Theorems.hex_ca.hex_ae.Thm_GlobalTheory_ModelSum_isDominant_map
import Theorems.hex_0f.hex_a2.Thm_GlobalTheory_ModelSum_mem_inl_or_inr
import Theorems.hex_a3.hex_d9.Thm_GlobalTheory_ModelSum_isNormalScheme_coprod
import Theorems.hex_a8.hex_e2.Thm_GlobalTheory_ModelSum_isReduced_of_isNormalScheme
import Theorems.hex_32.hex_23.Thm_GlobalTheory_ModelSum_noetherianSpace_of_isProjOver
import Theorems.hex_67.hex_ff.Thm_GlobalTheory_ModelSum_exists_pull
import Theorems.hex_27.hex_e5.Thm_GlobalTheory_ModelSum_map_comp
import Theorems.hex_35.hex_38.Thm_GlobalTheory_ModelSum_map_cancel
import Theorems.hex_37.hex_10.Thm_GlobalTheory_ModelSum_proper_of_map
import Theorems.hex_48.hex_f1.Thm_GlobalTheory_ModelSum_genericPoints_subset_abLocus
import Theorems.hex_35.hex_1b.Thm_GlobalTheory_ModelSum_hasModel_of_maps
import Theorems.hex_13.hex_2c.Thm_P2M_GlobalTheory_ModelSum_isDominant___e7c948cca375
import Theorems.hex_ba.hex_0e.Thm_GlobalTheory_ModelSum_good_of_two
import Theorems.hex_86.hex_d2.Thm_GlobalTheory_ModelSum_qproj_of_two
import Theorems.hex_8b.hex_2c.Thm_GlobalTheory_ModelSum_amp_of_two
import Theorems.hex_03.hex_77.Thm_GlobalTheory_Descent_flat
import Theorems.hex_5e.hex_69.Thm_GlobalTheory_Descent_freeIso_hom
import Theorems.hex_46.hex_12.Thm_GlobalTheory_HostModel_host_d
import Theorems.hex_a4.hex_ce.Thm_GlobalTheory_HostModel_host_rt
import Theorems.hex_98.hex_4b.Thm_GlobalTheory_HostModel_host_rt0_eq_I_mul_sqrt_seven
import Theorems.hex_53.hex_92.Thm_GlobalTheory_HostModel_host_w0_eq_halfSqrtNegSeven
import Theorems.hex_f4.hex_2b.Thm_GlobalTheory_HostModel_hypDatum_p
import Theorems.hex_76.hex_c2.Thm_GlobalTheory_HostModel_hypDatum_q
import Theorems.hex_dc.hex_ad.Thm_GlobalTheory_ProjPoint_hom_ext
import Theorems.hex_d7.hex_e1.Thm_GlobalTheory_ProjSpace_gradedMap_apply
import Theorems.hex_4f.hex_7f.Thm_GlobalTheory_ProjSpace_isProjOver_coprodDesc
import Theorems.hex_5b.hex_0c.Thm_GlobalTheory_ProjSpace_ptEquiv_mk
import Theorems.hex_a0.hex_d7.Thm_GlobalTheory_QCoh_Qcqs_appLinearBase_apply
import Theorems.hex_f3.hex_c6.Thm_GlobalTheory_QCoh_germLinear_apply
import Theorems.hex_7d.hex_4e.Thm_GlobalTheory_QCoh_resBasicOpen_apply
import Theorems.hex_1b.hex_0a.Thm_GlobalTheory_QCoh_resLinear_apply
import Theorems.hex_d4.hex_67.Thm_GlobalTheory_SectionLimit_exists_pull
import Theorems.hex_4c.hex_27.Thm_GlobalTheory_T_exists_abelianTriple_glue_two_open_immersions
import Theorems.hex_c5.hex_c6.Thm_GlobalTheory_UU_exists_pull
import Theorems.hex_74.hex_24.Thm_GlobalTheory_WeierstrassCurve_affineMap_affineX
import Theorems.hex_0a.hex_35.Thm_GlobalTheory_WeierstrassCurve_affineMap_affineY
import Theorems.hex_98.hex_04.Thm_GlobalTheory_WeierstrassCurve_affineMap_algebraMap
import Theorems.hex_24.hex_29.Thm_GlobalTheory_WeierstrassCurve_originMap_algebraMap
import Theorems.hex_91.hex_17.Thm_GlobalTheory_WeierstrassCurve_originMap_originW
import Theorems.hex_f1.hex_d7.Thm_GlobalTheory_WeierstrassCurve_originMap_originZ
import Theorems.hex_6c.hex_2a.Thm_GlobalTheory_powFn_powSecMk
import Theorems.hex_ae.hex_7f.Thm_GlobalTheory_powFn_secCast
import Theorems.hex_e8.hex_e6.Thm_GlobalTheory_powFn_secMul
import Theorems.hex_af.hex_71.Thm_GlobalTheory_powFn_secOfFn
import Theorems.hex_d2.hex_d2.Thm_GlobalTheory_powFn_secPow
import Theorems.hex_90.hex_70.Thm_GlobalTheory_restrictPoints_val
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.Descent.freeIso_hom
attribute [local simp] GlobalTheory.HostModel.host_d
attribute [local simp] GlobalTheory.HostModel.host_rt
attribute [local simp] GlobalTheory.HostModel.host_rt0_eq_I_mul_sqrt_seven
attribute [local simp] GlobalTheory.HostModel.host_w0_eq_halfSqrtNegSeven
attribute [local simp] GlobalTheory.HostModel.hypDatum_p
attribute [local simp] GlobalTheory.HostModel.hypDatum_q
attribute [local simp] GlobalTheory.ProjSpace.gradedMap_apply
attribute [local simp] GlobalTheory.ProjSpace.ptEquiv_mk
attribute [local simp] GlobalTheory.QCoh.Qcqs.appLinearBase_apply
attribute [local simp] GlobalTheory.QCoh.germLinear_apply
attribute [local simp] GlobalTheory.QCoh.resBasicOpen_apply
attribute [local simp] GlobalTheory.QCoh.resLinear_apply
attribute [local simp] GlobalTheory.WeierstrassCurve.affineMap_affineX
attribute [local simp] GlobalTheory.WeierstrassCurve.affineMap_affineY
attribute [local simp] GlobalTheory.WeierstrassCurve.affineMap_algebraMap
attribute [local simp] GlobalTheory.WeierstrassCurve.originMap_algebraMap
attribute [local simp] GlobalTheory.WeierstrassCurve.originMap_originW
attribute [local simp] GlobalTheory.WeierstrassCurve.originMap_originZ
attribute [local simp] GlobalTheory.powFn_powSecMk
attribute [local simp] GlobalTheory.powFn_secCast
attribute [local simp] GlobalTheory.powFn_secMul
attribute [local simp] GlobalTheory.powFn_secOfFn
attribute [local simp] GlobalTheory.powFn_secPow
attribute [local simp] GlobalTheory.restrictPoints_val



set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj TensorProduct Pointwise
open GlobalTheory.Models GlobalTheory.ModelSum
noncomputable section
open GlobalTheory GlobalTheory.ModelSum
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E}
variable {O : Type} [CommRing O] {M : Scheme.{0}} {sM : M ⟶ Sp O} {tM : SAB H M} {m n : ℕ} {r s : ℤ}
namespace GlobalTheory.ModelSum
namespace HasModel
theorem _root_.solution [IsNoetherianRing O] [IsReduced M] (hp : IsProper tM.G.hom) {V₁ V₂ : Scheme.{0}} (i₁ : V₁ ⟶ M)
    (i₂ : V₂ ⟶ M) [IsOpenImmersion i₁] [IsOpenImmersion i₂] (hd : Disjoint (Set.range i₁) (Set.range i₂))
    (hu : Dense (Set.range i₁ ∪ Set.range i₂)) {t₁ : SAB H V₁} {t₂ : SAB H V₂} (k₁ : SABMap t₁ tM i₁)
    (k₂ : SABMap t₂ tM i₂) (h₁ : HasModel (i₁ ≫ sM) t₁ m n r s) (h₂ : HasModel (i₂ ≫ sM) t₂ m n r s) :
    HasModel sM tM m n r s := by
  obtain ⟨C₁, rfl, rfl, rfl⟩ := h₁
  obtain ⟨C₂, hn, hr, hs⟩ := h₂
  have := isDominant_ι C₁.dense
  have := C₁.j_open
  have := C₁.j_dom
  have := isDominant_ι C₂.dense
  have := C₂.j_open
  have := C₂.j_dom
  have := C₁.flat
  have := C₂.flat
  have o₀ := isOpenImmersion_desc i₁ i₂ hd
  have d₀ : IsDominant (coprod.desc i₁ i₂) := ⟨by rwa [DenseRange, range_desc]⟩
  have o₁ := isOpenImmersion_map C₁.W.ι C₂.W.ι
  have d₁ := isDominant_map C₁.W.ι C₂.W.ι
  let a := coprod.map C₁.W.ι C₂.W.ι ≫ coprod.desc i₁ i₂
  have o₂ := isOpenImmersion_map C₁.j (𝟙 C₂.W.toScheme)
  have d₂ := isDominant_map C₁.j (𝟙 C₂.W.toScheme)
  have o₃ := isOpenImmersion_map (𝟙 C₁.Z) C₂.j
  have d₃ := isDominant_map (𝟙 C₁.Z) C₂.j
  have hZ := isNormalScheme_coprod C₁.normal C₂.normal
  have hP := ProjSpace.isProjOver_coprodDesc C₁.proj C₂.proj
  have := noetherianSpace_of_isProjOver hP
  have := isReduced_of_isNormalScheme hZ
  have : TopologicalSpace.NoetherianSpace (C₁.W.toScheme ⨿ C₂.W.toScheme : Scheme.{0}) :=
    (coprod.map C₁.j (𝟙 C₂.W.toScheme) ≫ coprod.map (𝟙 C₁.Z) C₂.j).isOpenEmbedding.isInducing.noetherianSpace
  have : TopologicalSpace.NoetherianSpace C₁.W.toScheme :=
    (coprod.inl : _ ⟶ C₁.W.toScheme ⨿ C₂.W.toScheme).isOpenEmbedding.isInducing.noetherianSpace
  have : TopologicalSpace.NoetherianSpace C₂.W.toScheme :=
    (coprod.inr : _ ⟶ C₁.W.toScheme ⨿ C₂.W.toScheme).isOpenEmbedding.isInducing.noetherianSpace
  obtain ⟨tY, ⟨p⟩⟩ := exists_pull a tM
  obtain ⟨q₁⟩ := map_comp C₁.m₁ k₁ rfl
  obtain ⟨q₂⟩ := map_comp C₂.m₁ k₂ rfl
  obtain ⟨p₁⟩ := map_cancel (g := coprod.inl) q₁ p (by rw [coprod.inl_map_assoc, coprod.inl_desc])
  obtain ⟨p₂⟩ := map_cancel (g := coprod.inr) q₂ p (by rw [coprod.inr_map_assoc, coprod.inr_desc])
  have pY := proper_of_map p hp
  obtain ⟨t', ⟨u₀⟩, ⟨u₁⟩⟩ := GlobalTheory.T.exists_abelianTriple_glue_two_open_immersions E H _ _ _ _ (coprod.map C₁.j (𝟙 C₂.W.toScheme)) coprod.inl coprod.inl C₁.j _ _ _
    p₁ C₁.m₂ o₂ inferInstance (isPullback_inl_inl_coprodMap _ _).flip (fun x => by
      obtain h | ⟨y, rfl⟩ := mem_inl_or_inr x
      · exact .inr h
      · exact .inl ⟨(coprod.inr : _ ⟶ C₁.W.toScheme ⨿ C₂.W.toScheme) y, by
          rw [← Scheme.Hom.comp_apply, coprod.inr_map, Category.id_comp]⟩)
    ⟨isReduced_of_isOpenImmersion a, fun _ _ _ _ _ _ _ => inferInstance⟩
    ⟨isReduced_of_isNormalScheme C₁.normal, genericPoints_subset_abLocus C₁.m₂ (proper_of_map q₁ hp)⟩
  obtain ⟨v₂⟩ := map_comp (k := coprod.inr) p₂ u₀ (by simp)
  obtain ⟨t, ⟨w₀⟩, ⟨w₂⟩⟩ := GlobalTheory.T.exists_abelianTriple_glue_two_open_immersions E H _ _ _ _ (coprod.map (𝟙 C₁.Z) C₂.j) coprod.inr coprod.inr C₂.j _ _ _
    v₂ C₂.m₂ o₃ inferInstance (isPullback_inr_inr_coprodMap _ _).flip (fun x => by
      obtain ⟨y, rfl⟩ | h := mem_inl_or_inr x
      · exact .inl ⟨(coprod.inl : _ ⟶ C₁.Z ⨿ C₂.W.toScheme) y, by
          rw [← Scheme.Hom.comp_apply, coprod.inl_map, Category.id_comp]⟩
      · exact .inr h)
    ⟨isReduced_of_isOpenImmersion (coprod.map (𝟙 C₁.Z) C₂.j), genericPoints_subset_abLocus u₀ pY⟩
    ⟨isReduced_of_isNormalScheme C₂.normal, genericPoints_subset_abLocus C₂.m₂ (proper_of_map q₂ hp)⟩
  obtain ⟨w₁⟩ := map_comp (k := coprod.inl) u₁ w₀ (by simp)
  obtain ⟨w⟩ := map_comp u₀ w₀ rfl
  obtain ⟨A, e₁, e₂, e₃⟩ := amp_of_two w₁ w₂ (isCompl_range_inl_inr _ _) C₁.amp C₂.amp hn hr hs
  rw [← e₁, ← e₂, ← e₃]
  refine hasModel_of_maps a _ (coprod.desc C₁.s C₂.s) hZ hP ?_ t
    (qproj_of_two w₁ w₂ (isCompl_range_inl_inr _ _) _ (by rw [coprod.inl_desc]; exact C₁.qproj)
      (by rw [coprod.inr_desc]; exact C₂.qproj))
    (good_of_two w₁ w₂ mem_inl_or_inr C₁.good C₂.good) ?_ p w A
  · have : IsZariskiLocalAtSource @Flat := HasRingHomProperty.instIsZariskiLocalAtSource
    refine IsZariskiLocalAtSource.of_openCover (P := @Flat) (coprodOpenCover.{0, 0} C₁.Z C₂.Z) ?_
    rintro (_ | _)
    · exact (coprod.inl_desc C₁.s C₂.s).symm ▸ C₁.flat
    · exact (coprod.inr_desc C₁.s C₂.s).symm ▸ C₂.flat
  · refine coprod.hom_ext ?_ ?_
    · simp only [a, Category.assoc, coprod.inl_map_assoc, coprod.inl_desc, coprod.inl_desc_assoc, Category.id_comp,
        C₁.j_over]
    · simp only [a, Category.assoc, coprod.inr_map_assoc, coprod.inr_desc, coprod.inr_desc_assoc, Category.id_comp,
        C₂.j_over]
end HasModel
end GlobalTheory.ModelSum
