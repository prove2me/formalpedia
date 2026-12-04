-- Prove2me | solution 1 for FunctorialResolution.EmbeddedResolution.EmbeddedBlowupSequence.exists_irreducibleComponent_isGenericPoint_strictTransformMap
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T15:47:00.292621+00:00
-- url     : https://prove2.me/submissions/975c48cc-9d76-4210-a3ad-76e2066ce82d

import Mathlib
import Definitions.hex_ce.hex_73.Def_Development_ResolutionOfSingularities_Foundations_Blowup_BlowupBasic
import Definitions.hex_0b.hex_87.Def_Development_ResolutionOfSingularities_Foundations_Blowup_BlowupIsoOffCenter
import Definitions.hex_08.hex_c9.Def_Development_ResolutionOfSingularities_Foundations_Blowup_BlowupProperties
import Definitions.hex_4d.hex_55.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IteratedBlowups_ClopenRestriction
import Definitions.hex_9b.hex_6f.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IteratedBlowups_BlowupSequenceBasic
import Definitions.hex_be.hex_8d.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IteratedBlowups_StrictTransform
import Definitions.hex_36.hex_60.Def_Development_ResolutionOfSingularities_EmbeddedResolution_AlgebraicPreliminaries_GenericPointImage
import Definitions.hex_a3.hex_da.Def_Development_ResolutionOfSingularities_EmbeddedResolution_StrongResolution_DetachedLocus
import Definitions.hex_fc.hex_87.Def_Development_ResolutionOfSingularities_EmbeddedResolution_StrongResolution_EmbeddedBlowupSequence
import Definitions.hex_3b.hex_b8.Def_Development_ResolutionOfSingularities_EmbeddedResolution_StrongResolution_EmbeddedStrictTransform
import Definitions.hex_7d.hex_b4.Def_Development_ResolutionOfSingularities_EmbeddedResolution_StrongResolution_DiscardedLocus
import Definitions.hex_d0.hex_78.Def_Development_ResolutionOfSingularities_Foundations_BlowupUniversalProperty
import Definitions.hex_88.hex_bf.Def_Development_ResolutionOfSingularities_EmbeddedResolution_ResolutionOfSingularities
import Definitions.hex_59.hex_01.Def_Development_ResolutionOfSingularities_EmbeddedResolution_EtaleCoordinates_StrictNormalCrossings
import Definitions.hex_a9.hex_e2.Def_Development_ResolutionOfSingularities_EmbeddedResolution_StrongResolution_GenericPointsAvoidCenter
import Theorems.hex_e6.hex_64.Thm_FunctorialResolution_EmbeddedResolution_nonempty_inter_of_dense_of_mem_irreducibleComponents
import Theorems.hex_be.hex_9f.Thm_P2M_FunctorialResolution_EmbeddedResolution_EmbeddedBlowupSequence_isClosedEmbedding_strictTransform__8f217041c380
import Theorems.hex_7a.hex_78.Thm_FunctorialResolution_EmbeddedResolution_EmbeddedBlowupSequence_noetherianSpace_strictTransform_of_isNoetherian
import Theorems.hex_52.hex_88.Thm_P2M_FunctorialResolution_EmbeddedResolution_EmbeddedBlowupSequence_range_strictTransform__succ_0db3107f9ff2
import Theorems.hex_50.hex_dc.Thm_FunctorialResolution_EmbeddedResolution_EmbeddedBlowupSequence_mem_ambientCenterSupportCompl
import Theorems.hex_2f.hex_51.Thm_FunctorialResolution_EmbeddedResolution_EmbeddedBlowupSequence_isIso_blowdown_restrict_ambientCenterSupportCompl
import Theorems.hex_d5.hex_0d.Thm_FunctorialResolution_EmbeddedResolution_EmbeddedBlowupSequence_mem_strictTransformOffCenter
import Theorems.hex_fb.hex_be.Thm_FunctorialResolution_EmbeddedResolution_EmbeddedBlowupSequence_mem_strictTransformMapPreimageOffCenter
import Theorems.hex_e4.hex_c9.Thm_FunctorialResolution_Blowup_reesDegreeZeroEquiv_apply
import Theorems.hex_b4.hex_d3.Thm_FunctorialResolution_EmbeddedResolution_AffineSpacePrincipalizationData_blowupSequence_center
import Theorems.hex_9e.hex_ed.Thm_FunctorialResolution_EmbeddedResolution_AffineSpacePrincipalizationData_blowupSequence_length
import Theorems.hex_aa.hex_43.Thm_FunctorialResolution_EmbeddedResolution_AffineSpacePrincipalizationData_blowupSequence_tower
import Theorems.hex_3f.hex_53.Thm_FunctorialResolution_EmbeddedResolution_AffineSpacePrincipalizationData_discardedUnion_succ
import Theorems.hex_ea.hex_e3.Thm_FunctorialResolution_EmbeddedResolution_AffineSpacePrincipalizationData_discardedUnion_zero
import Theorems.hex_7f.hex_47.Thm_FunctorialResolution_EmbeddedResolution_AffineSpacePrincipalizationData_strictTransformIdeal_succ
import Theorems.hex_ec.hex_5a.Thm_FunctorialResolution_EmbeddedResolution_AffineSpacePrincipalizationData_strictTransformIdeal_zero
import Theorems.hex_0f.hex_45.Thm_FunctorialResolution_EmbeddedResolution_EmbeddedBlowupSequence_detachedCoprod_succ
import Theorems.hex_a8.hex_b2.Thm_FunctorialResolution_EmbeddedResolution_EmbeddedBlowupSequence_detachedCoprod_zero
import Theorems.hex_cf.hex_93.Thm_FunctorialResolution_EmbeddedResolution_EmbeddedBlowupSequence_inducedBlowups_center
import Theorems.hex_3d.hex_71.Thm_FunctorialResolution_EmbeddedResolution_EmbeddedBlowupSequence_inducedBlowups_length
import Theorems.hex_48.hex_c7.Thm_FunctorialResolution_EmbeddedResolution_EmbeddedBlowupSequence_inducedBlowups_tower
import Theorems.hex_5c.hex_c2.Thm_FunctorialResolution_EmbeddedResolution_EmbeddedBlowupSequence_mem_detachedComponents
import Theorems.hex_02.hex_c5.Thm_FunctorialResolution_EmbeddedResolution_EmbeddedBlowupSequence_strictTransformIdeal_succ
import Theorems.hex_ec.hex_88.Thm_FunctorialResolution_EmbeddedResolution_EmbeddedBlowupSequence_strictTransformIdeal_zero
import Theorems.hex_8e.hex_3e.Thm_FunctorialResolution_EmbeddedResolution_EmbeddedResolutionRule_toAffineResolutionRule_apply
import Theorems.hex_f4.hex_b7.Thm_FunctorialResolution_EmbeddedResolution_EtaleChart_ofCoords_map
import Theorems.hex_49.hex_cd.Thm_FunctorialResolution_EmbeddedResolution_SequenceOfBlowups_nontrivialIndex_zero
import Theorems.hex_58.hex_0a.Thm_FunctorialResolution_EmbeddedResolution_SequenceOfBlowups_withoutIsoBlowups_center
import Theorems.hex_c2.hex_f6.Thm_FunctorialResolution_EmbeddedResolution_SequenceOfBlowups_withoutIsoBlowups_length
import Theorems.hex_fd.hex_47.Thm_FunctorialResolution_EmbeddedResolution_SequenceOfBlowups_withoutIsoBlowups_schemeAt
import Theorems.hex_85.hex_0e.Thm_FunctorialResolution_EmbeddedResolution_coe_complOpensOfIsClosed
import Theorems.hex_af.hex_48.Thm_FunctorialResolution_EmbeddedResolution_coordVectorInl_inl
import Theorems.hex_1a.hex_80.Thm_FunctorialResolution_EmbeddedResolution_coordVectorInl_inr
import Theorems.hex_5b.hex_9a.Thm_FunctorialResolution_EmbeddedResolution_coordVectorInr_inl
import Theorems.hex_a3.hex_3a.Thm_FunctorialResolution_EmbeddedResolution_coordVectorInr_inr
import Theorems.hex_46.hex_a4.Thm_FunctorialResolution_EmbeddedResolution_pullbackCoord_def
import Theorems.hex_63.hex_39.Thm_IsOpenMap_mem_closure_singleton_of_apply
import Theorems.hex_35.hex_87.Thm_P2M_FunctorialResolution_EmbeddedResolution_AffineSpacePrincipalizationData_strictTransformMap_comp_strictTransform__d73a75e45c4a
import Theorems.hex_da.hex_56.Thm_P2M_FunctorialResolution_EmbeddedResolution_EmbeddedBlowupSequence_strictTransformMap_comp_strictTransform__e57863292142
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] FunctorialResolution.Blowup.reesDegreeZeroEquiv_apply
attribute [local simp] FunctorialResolution.EmbeddedResolution.AffineSpacePrincipalizationData.blowupSequence_center
attribute [local simp] FunctorialResolution.EmbeddedResolution.AffineSpacePrincipalizationData.blowupSequence_length
attribute [local simp] FunctorialResolution.EmbeddedResolution.AffineSpacePrincipalizationData.blowupSequence_tower
attribute [local simp] FunctorialResolution.EmbeddedResolution.AffineSpacePrincipalizationData.discardedUnion_succ
attribute [local simp] FunctorialResolution.EmbeddedResolution.AffineSpacePrincipalizationData.discardedUnion_zero
attribute [local simp] FunctorialResolution.EmbeddedResolution.AffineSpacePrincipalizationData.strictTransformIdeal_succ
attribute [local simp] FunctorialResolution.EmbeddedResolution.AffineSpacePrincipalizationData.strictTransformIdeal_zero
attribute [local simp] FunctorialResolution.EmbeddedResolution.EmbeddedBlowupSequence.detachedCoprod_succ
attribute [local simp] FunctorialResolution.EmbeddedResolution.EmbeddedBlowupSequence.detachedCoprod_zero
attribute [local simp] FunctorialResolution.EmbeddedResolution.EmbeddedBlowupSequence.inducedBlowups_center
attribute [local simp] FunctorialResolution.EmbeddedResolution.EmbeddedBlowupSequence.inducedBlowups_length
attribute [local simp] FunctorialResolution.EmbeddedResolution.EmbeddedBlowupSequence.inducedBlowups_tower
attribute [local simp] FunctorialResolution.EmbeddedResolution.EmbeddedBlowupSequence.strictTransformIdeal_succ
attribute [local simp] FunctorialResolution.EmbeddedResolution.EmbeddedBlowupSequence.strictTransformIdeal_zero
attribute [local simp] FunctorialResolution.EmbeddedResolution.EmbeddedResolutionRule.toAffineResolutionRule_apply
attribute [local simp] FunctorialResolution.EmbeddedResolution.EtaleChart.ofCoords_map
attribute [local simp] FunctorialResolution.EmbeddedResolution.SequenceOfBlowups.nontrivialIndex_zero
attribute [local simp] FunctorialResolution.EmbeddedResolution.SequenceOfBlowups.withoutIsoBlowups_center
attribute [local simp] FunctorialResolution.EmbeddedResolution.SequenceOfBlowups.withoutIsoBlowups_length
attribute [local simp] FunctorialResolution.EmbeddedResolution.SequenceOfBlowups.withoutIsoBlowups_schemeAt
attribute [local simp] FunctorialResolution.EmbeddedResolution.coe_complOpensOfIsClosed
attribute [local simp] FunctorialResolution.EmbeddedResolution.coordVectorInl_inl
attribute [local simp] FunctorialResolution.EmbeddedResolution.coordVectorInl_inr
attribute [local simp] FunctorialResolution.EmbeddedResolution.coordVectorInr_inl
attribute [local simp] FunctorialResolution.EmbeddedResolution.coordVectorInr_inr
attribute [local simp] FunctorialResolution.EmbeddedResolution.pullbackCoord_def


attribute [local simp] FunctorialResolution.EmbeddedResolution.EmbeddedBlowupSequence.mem_ambientCenterSupportCompl
attribute [local simp] FunctorialResolution.EmbeddedResolution.EmbeddedBlowupSequence.mem_strictTransformOffCenter

set_option autoImplicit false
universe u
open CategoryTheory AlgebraicGeometry TopologicalSpace
noncomputable section
open FunctorialResolution FunctorialResolution.EmbeddedResolution
open FunctorialResolution.EmbeddedResolution.EmbeddedBlowupSequence
variable {k : Type u} [Field k] [CharZero k] {Y : Scheme.{u}} [AlgebraicGeometry.IsAffine Y]
  {pY : Y ⟶ Spec (CommRingCat.of k)} [AlgebraicGeometry.LocallyOfFiniteType pY]
variable (S : EmbeddedBlowupSequence k Y pY)
namespace FunctorialResolution.EmbeddedResolution.EmbeddedBlowupSequence
theorem _root_.solution [AlgebraicGeometry.IsReduced Y]
    (hN : ∀ j ≤ S.length, AlgebraicGeometry.IsNoetherian (S.schemeAt j)) (i : ℕ) (hi : i < S.length)
    (C : Set ↥(S.strictTransform (i + 1))) (hC : C ∈ irreducibleComponents ↥(S.strictTransform (i + 1)))
    (η : ↥(S.strictTransform (i + 1))) (hη : IsGenericPoint η C) :
    ∃ C' : Set ↥(S.strictTransform i), C' ∈ irreducibleComponents ↥(S.strictTransform i) ∧
      IsGenericPoint ((S.strictTransformMap i).base η) C' ∧ C' ∉ S.detachedComponents i := by
  classical
  have hns1 : TopologicalSpace.NoetherianSpace ↥(S.strictTransform (i + 1)) :=
    S.noetherianSpace_strictTransform_of_isNoetherian hN (i + 1) hi
  have hisoG : CategoryTheory.IsIso (S.blowdown i ∣_ S.ambientCenterSupportCompl i) :=
    S.isIso_blowdown_restrict_ambientCenterSupportCompl i hi
  have hcont0 : Continuous ⇑(S.strictTransformι i).base := (S.strictTransformι i).base.hom.continuous
  have hcontf : Continuous ⇑(S.strictTransformMap i).base := (S.strictTransformMap i).base.hom.continuous
  have hcontι' : Continuous ⇑(Scheme.Opens.ι (S.blowdown i ⁻¹ᵁ S.ambientCenterSupportCompl i)).base :=
    (Scheme.Opens.ι (S.blowdown i ⁻¹ᵁ S.ambientCenterSupportCompl i)).base.hom.continuous
  have hcontginv : Continuous ⇑(CategoryTheory.inv (S.blowdown i ∣_ S.ambientCenterSupportCompl i)).base :=
    (CategoryTheory.inv (S.blowdown i ∣_ S.ambientCenterSupportCompl i)).base.hom.continuous
  have hcomm : ∀ x : ↥(S.strictTransform (i + 1)),
      (S.strictTransformι i).base ((S.strictTransformMap i).base x)
        = (S.blowdown i).base ((S.strictTransformι (i + 1)).base x) := by
    intro x
    have h2 : (S.strictTransformMap i ≫ S.strictTransformι i).base x
        = (S.strictTransformι (i + 1) ≫ S.blowdown i).base x := by
      rw [S.strictTransformMap_comp_strictTransformι i]
    exact h2
  have hrange0 : Set.range ⇑(S.strictTransformι i).base
      = ((S.strictTransformIdeal i).support : Set ↥(S.schemeAt i)) :=
    AlgebraicGeometry.Scheme.IdealSheafData.range_subschemeι ..
  have hrange1 : Set.range ⇑(S.strictTransformι (i + 1)).base
      = closure (⇑(S.blowdown i).base ⁻¹'
        (((S.strictTransformIdeal i).support : Set ↥(S.schemeAt i)) \
          ((S.ambientCenter i).support : Set ↥(S.schemeAt i)))) :=
    S.range_strictTransformι_succ hN i hi
  have hemb1 : Topology.IsClosedEmbedding ⇑(S.strictTransformι (i + 1)).base :=
    S.isClosedEmbedding_strictTransformι (i + 1)
  have hemb0 : Topology.IsClosedEmbedding ⇑(S.strictTransformι i).base := S.isClosedEmbedding_strictTransformι i
  have hrU : Set.range ⇑(Scheme.Opens.ι (S.ambientCenterSupportCompl i)).base
      = ((S.ambientCenterSupportCompl i : (S.schemeAt i).Opens) : Set ↥(S.schemeAt i)) := by
    rw [Scheme.Opens.range_ι]
  have hrU' : Set.range ⇑(Scheme.Opens.ι (S.blowdown i ⁻¹ᵁ S.ambientCenterSupportCompl i)).base
      = ((S.blowdown i ⁻¹ᵁ S.ambientCenterSupportCompl i : (S.schemeAt (i + 1)).Opens) :
          Set ↥(S.schemeAt (i + 1))) := by
    rw [Scheme.Opens.range_ι]
  have hιinj : Function.Injective ⇑(Scheme.Opens.ι (S.ambientCenterSupportCompl i)).base :=
    (Scheme.Opens.ι (S.ambientCenterSupportCompl i)).isEmbedding.injective
  have hιopen : IsOpenMap ⇑(Scheme.Opens.ι (S.ambientCenterSupportCompl i)).base := by
    refine (Scheme.Opens.ι (S.ambientCenterSupportCompl i)).isEmbedding.toIsInducing.isOpenMap ?_
    rw [hrU]
    exact (S.ambientCenterSupportCompl i).2
  have hgcomm : ∀ x : ↥((S.blowdown i ⁻¹ᵁ S.ambientCenterSupportCompl i).toScheme),
      (Scheme.Opens.ι (S.ambientCenterSupportCompl i)).base
          ((S.blowdown i ∣_ S.ambientCenterSupportCompl i).base x)
        = (S.blowdown i).base
          ((Scheme.Opens.ι (S.blowdown i ⁻¹ᵁ S.ambientCenterSupportCompl i)).base x) := by
    intro x
    have h2 : ((S.blowdown i ∣_ S.ambientCenterSupportCompl i) ≫
          Scheme.Opens.ι (S.ambientCenterSupportCompl i)).base x
        = (Scheme.Opens.ι (S.blowdown i ⁻¹ᵁ S.ambientCenterSupportCompl i) ≫ S.blowdown i).base x := by
      rw [morphismRestrict_ι]
    exact h2
  have hggi : ∀ y : ↥((S.ambientCenterSupportCompl i).toScheme),
      (S.blowdown i ∣_ S.ambientCenterSupportCompl i).base
          ((CategoryTheory.inv (S.blowdown i ∣_ S.ambientCenterSupportCompl i)).base y) = y := by
    intro y
    have h2 : (CategoryTheory.inv (S.blowdown i ∣_ S.ambientCenterSupportCompl i) ≫
        (S.blowdown i ∣_ S.ambientCenterSupportCompl i)).base y = y := by
      rw [CategoryTheory.IsIso.inv_hom_id]
      simp
    exact h2
  have hgig : ∀ x : ↥((S.blowdown i ⁻¹ᵁ S.ambientCenterSupportCompl i).toScheme),
      (CategoryTheory.inv (S.blowdown i ∣_ S.ambientCenterSupportCompl i)).base
          ((S.blowdown i ∣_ S.ambientCenterSupportCompl i).base x) = x := by
    intro x
    have h2 : ((S.blowdown i ∣_ S.ambientCenterSupportCompl i) ≫
        CategoryTheory.inv (S.blowdown i ∣_ S.ambientCenterSupportCompl i)).base x = x := by
      rw [CategoryTheory.IsIso.hom_inv_id]
      simp
    exact h2
  have hLift : ∀ c : ↥(S.schemeAt i),
      c ∉ ((S.ambientCenter i).support : Set ↥(S.schemeAt i)) →
      ∃ c' : ↥(S.schemeAt (i + 1)), (S.blowdown i).base c' = c := by
    intro c hc
    have hcU : c ∈ Set.range ⇑(Scheme.Opens.ι (S.ambientCenterSupportCompl i)).base := by
      rw [hrU]
      exact hc
    obtain ⟨y, hy⟩ := hcU
    refine ⟨(Scheme.Opens.ι (S.blowdown i ⁻¹ᵁ S.ambientCenterSupportCompl i)).base
      ((CategoryTheory.inv (S.blowdown i ∣_ S.ambientCenterSupportCompl i)).base y), ?_⟩
    rw [← hgcomm, hggi, hy]
  have hLiftNext : ∀ c' e' : ↥(S.schemeAt (i + 1)),
      (S.blowdown i).base c' ∉ ((S.ambientCenter i).support : Set ↥(S.schemeAt i)) →
      (S.blowdown i).base e' ∉ ((S.ambientCenter i).support : Set ↥(S.schemeAt i)) →
      (S.blowdown i).base e'
          ∈ closure ({(S.blowdown i).base c'} : Set ↥(S.schemeAt i)) →
      e' ∈ closure ({c'} : Set ↥(S.schemeAt (i + 1))) := by
    intro c' e' hc' he' hsp
    have hc'' : c' ∈ Set.range ⇑(Scheme.Opens.ι (S.blowdown i ⁻¹ᵁ S.ambientCenterSupportCompl i)).base := by
      rw [hrU']
      exact hc'
    have he'' : e' ∈ Set.range ⇑(Scheme.Opens.ι (S.blowdown i ⁻¹ᵁ S.ambientCenterSupportCompl i)).base := by
      rw [hrU']
      exact he'
    obtain ⟨x, hx⟩ := hc''
    obtain ⟨w, hw⟩ := he''
    have hsp2 : (Scheme.Opens.ι (S.ambientCenterSupportCompl i)).base
          ((S.blowdown i ∣_ S.ambientCenterSupportCompl i).base w)
        ∈ closure ({(Scheme.Opens.ι (S.ambientCenterSupportCompl i)).base
          ((S.blowdown i ∣_ S.ambientCenterSupportCompl i).base x)} : Set ↥(S.schemeAt i)) := by
      rw [hgcomm w, hgcomm x, hx, hw]
      exact hsp
    have hsp3 := IsOpenMap.mem_closure_singleton_of_apply hιopen hιinj hsp2
    have hsp4 := specializes_iff_mem_closure.mp
      ((specializes_iff_mem_closure.mpr hsp3).map hcontginv)
    rw [hgig w, hgig x] at hsp4
    have hsp5 := specializes_iff_mem_closure.mp
      ((specializes_iff_mem_closure.mpr hsp4).map hcontι')
    rw [hx, hw] at hsp5
    exact hsp5
  have hWsub : (⇑(S.blowdown i).base ⁻¹'
        (((S.strictTransformIdeal i).support : Set ↥(S.schemeAt i)) \
          ((S.ambientCenter i).support : Set ↥(S.schemeAt i))))
      ⊆ ⇑(S.strictTransformι (i + 1)).base ''
        (↑(S.strictTransformMapPreimageOffCenter i) : Set ↥(S.strictTransform (i + 1))) := by
    intro w hw
    have hwr : w ∈ Set.range ⇑(S.strictTransformι (i + 1)).base := by
      rw [hrange1]
      exact subset_closure hw
    obtain ⟨a, ha⟩ := hwr
    refine ⟨a, ?_, ha⟩
    refine (S.mem_strictTransformMapPreimageOffCenter i a).mpr ?_
    rw [hcomm a, ha]
    exact hw.2
  have hVdense : Dense (↑(S.strictTransformMapPreimageOffCenter i) : Set ↥(S.strictTransform (i + 1))) := by
    intro x
    have h2 := closure_mono hWsub
    rw [← hrange1] at h2
    have h3 := h2 (Set.mem_range_self x)
    rw [hemb1.closure_image_eq] at h3
    obtain ⟨y, hy, hyx⟩ := h3
    rwa [hemb1.injective hyx] at hy
  have hηZ : (S.strictTransformι i).base ((S.strictTransformMap i).base η)
      ∉ ((S.ambientCenter i).support : Set ↥(S.schemeAt i)) := by
    obtain ⟨y, hyC, hyV⟩ :=
      nonempty_inter_of_dense_of_mem_irreducibleComponents hVdense hC
    have hyc : y ∈ closure ({η} : Set ↥(S.strictTransform (i + 1))) := by
      rw [hη]
      exact hyC
    obtain ⟨z, hzV, hzη⟩ :=
      (mem_closure_iff.mp hyc) (↑(S.strictTransformMapPreimageOffCenter i) : Set ↥(S.strictTransform (i + 1)))
        (S.strictTransformMapPreimageOffCenter i).2 hyV
    rw [Set.mem_singleton_iff] at hzη
    rw [hzη] at hzV
    exact (S.mem_strictTransformMapPreimageOffCenter i η).mp hzV
  have hExistsPreimage : ∀ ξ : ↥(S.strictTransform i),
      (S.strictTransformMap i).base η ∈ closure ({ξ} : Set ↥(S.strictTransform i)) →
      ∃ z : ↥(S.strictTransform (i + 1)), (S.strictTransformMap i).base z = ξ ∧
        η ∈ closure ({z} : Set ↥(S.strictTransform (i + 1))) := by
    intro ξ hmem
    have h1 : (S.strictTransformι i).base ((S.strictTransformMap i).base η)
        ∈ closure ({(S.strictTransformι i).base ξ} : Set ↥(S.schemeAt i)) :=
      specializes_iff_mem_closure.mp ((specializes_iff_mem_closure.mpr hmem).map hcont0)
    have hξZ : (S.strictTransformι i).base ξ ∉ ((S.ambientCenter i).support : Set ↥(S.schemeAt i)) := by
      obtain ⟨t, htc, hts⟩ := (mem_closure_iff.mp h1)
        (((S.ambientCenter i).support : Set ↥(S.schemeAt i))ᶜ)
        ((S.ambientCenter i).support.2).isOpen_compl hηZ
      rw [Set.mem_singleton_iff] at hts
      rwa [hts] at htc
    obtain ⟨c', hc'⟩ := hLift ((S.strictTransformι i).base ξ) hξZ
    have hc'W : c' ∈ ⇑(S.blowdown i).base ⁻¹'
        (((S.strictTransformIdeal i).support : Set ↥(S.schemeAt i)) \
          ((S.ambientCenter i).support : Set ↥(S.schemeAt i))) := by
      have h5 : (S.blowdown i).base c' ∈ (((S.strictTransformIdeal i).support : Set ↥(S.schemeAt i)) \
          ((S.ambientCenter i).support : Set ↥(S.schemeAt i))) := by
        rw [hc']
        refine ⟨?_, hξZ⟩
        rw [← hrange0]
        exact Set.mem_range_self ξ
      exact h5
    have hc'r : c' ∈ Set.range ⇑(S.strictTransformι (i + 1)).base := by
      rw [hrange1]
      exact subset_closure hc'W
    obtain ⟨z, hz⟩ := hc'r
    have hfz : (S.strictTransformMap i).base z = ξ := by
      apply hemb0.injective
      rw [hcomm z, hz, hc']
    refine ⟨z, hfz, ?_⟩
    have hspec : (S.blowdown i).base ((S.strictTransformι (i + 1)).base η)
        ∈ closure ({(S.blowdown i).base c'} : Set ↥(S.schemeAt i)) := by
      rw [hc', ← hcomm η]
      exact h1
    have hstep := hLiftNext c' ((S.strictTransformι (i + 1)).base η) (by rw [hc']; exact hξZ)
      (by rw [← hcomm η]; exact hηZ) hspec
    rw [← hz] at hstep
    exact specializes_iff_mem_closure.mp
      (hemb1.isInducing.specializes_iff.mp (specializes_iff_mem_closure.mpr hstep))
  have hmemComp : closure ({(S.strictTransformMap i).base η} : Set ↥(S.strictTransform i))
      ∈ irreducibleComponents ↥(S.strictTransform i) := by
    refine ⟨isIrreducible_singleton.closure, ?_⟩
    intro D hD hsub
    obtain ⟨ξ, hξ⟩ := QuasiSober.sober hD.closure isClosed_closure
    have hξ0 : (S.strictTransformMap i).base η ∈ closure ({ξ} : Set ↥(S.strictTransform i)) := by
      rw [hξ]
      exact subset_closure (hsub (subset_closure rfl))
    obtain ⟨z, hfz, hηz⟩ := hExistsPreimage ξ hξ0
    have hCz : C ⊆ closure ({z} : Set ↥(S.strictTransform (i + 1))) := by
      rw [← hη]
      exact closure_minimal (Set.singleton_subset_iff.mpr hηz) isClosed_closure
    have hzC : closure ({z} : Set ↥(S.strictTransform (i + 1))) ⊆ C :=
      hC.2 isIrreducible_singleton.closure hCz
    have hzη : z ∈ closure ({η} : Set ↥(S.strictTransform (i + 1))) := by
      rw [hη]
      exact hzC (subset_closure rfl)
    have hξmem : ξ ∈ closure ({(S.strictTransformMap i).base η} : Set ↥(S.strictTransform i)) := by
      have hmap := specializes_iff_mem_closure.mp
        ((specializes_iff_mem_closure.mpr hzη).map hcontf)
      rwa [hfz] at hmap
    intro d hd
    have hd' : d ∈ closure ({ξ} : Set ↥(S.strictTransform i)) := by
      rw [hξ]
      exact subset_closure hd
    exact closure_minimal (Set.singleton_subset_iff.mpr hξmem) isClosed_closure hd'
  have hnotfr : closure ({(S.strictTransformMap i).base η} : Set ↥(S.strictTransform i))
      ∉ S.detachedComponents i := by
    intro hfr
    have h2 := ((S.mem_detachedComponents i _).mp hfr).2
    exact hηZ (h2 ⟨(S.strictTransformMap i).base η, subset_closure rfl, rfl⟩)
  exact ⟨closure ({(S.strictTransformMap i).base η} : Set ↥(S.strictTransform i)), hmemComp, rfl, hnotfr⟩
end FunctorialResolution.EmbeddedResolution.EmbeddedBlowupSequence
