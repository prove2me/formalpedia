-- Prove2me | solution 1 for FunctorialResolution.EmbeddedResolution.ChartPushforward.inducedBlowups_isomorphic
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-05T18:46:25.792493+00:00
-- url     : https://prove2.me/submissions/da68ef72-13aa-4371-ae8e-f18bec5f37b4

import Mathlib
import Theorems.hex_f0.hex_78.Thm_FunctorialResolution_EmbeddedResolution_ChartPushforward_strictTransformIso_hom_comp_strictTransformMap
import Definitions.hex_ce.hex_73.Def_Development_ResolutionOfSingularities_Foundations_Blowup_BlowupBasic
import Definitions.hex_83.hex_52.Def_Development_ResolutionOfSingularities_Foundations_Blowup_BlowupCoproduct
import Definitions.hex_f3.hex_6f.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IteratedBlowups_BlowupSequenceRelations
import Definitions.hex_e6.hex_a7.Def_Development_ResolutionOfSingularities_EmbeddedResolution_ResolutionDescent_ChartPushforward
import Definitions.hex_e3.hex_ef.Def_Development_ResolutionOfSingularities_EmbeddedResolution_ResolutionDescent_DetachedLocusPushforward
import Definitions.hex_32.hex_1d.Def_Development_ResolutionOfSingularities_EmbeddedResolution_ResolutionDescent_IsoBlowupRemoval
import Definitions.hex_fc.hex_87.Def_Development_ResolutionOfSingularities_EmbeddedResolution_StrongResolution_EmbeddedBlowupSequence
import Definitions.hex_7e.hex_dc.Def_Development_ResolutionOfSingularities_EmbeddedResolution_StrongResolution_StrictTransformTower
import Definitions.hex_3b.hex_b8.Def_Development_ResolutionOfSingularities_EmbeddedResolution_StrongResolution_EmbeddedStrictTransform
import Definitions.hex_8b.hex_00.Def_Development_ResolutionOfSingularities_EmbeddedResolution_StrongResolution_SequenceIsomorphism
import Definitions.hex_aa.hex_62.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IteratedBlowups_RemoveIsoBlowups
import Definitions.hex_9b.hex_6f.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IteratedBlowups_BlowupSequenceBasic
import Definitions.hex_cb.hex_02.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IdealPrincipalization_MarkedBlowupSequence_IdealBlowupSequence
import Definitions.hex_ba.hex_be.Def_Development_ResolutionOfSingularities_EmbeddedResolution_StrongResolution_StrongResolution
import Definitions.hex_d0.hex_78.Def_Development_ResolutionOfSingularities_Foundations_BlowupUniversalProperty
import Definitions.hex_88.hex_bf.Def_Development_ResolutionOfSingularities_EmbeddedResolution_ResolutionOfSingularities
import Definitions.hex_cb.hex_97.Def_Development_ResolutionOfSingularities_EmbeddedResolution_ResolutionDescent_InactiveTotalSpacePushforward
import Theorems.hex_aa.hex_9a.Thm_FunctorialResolution_EmbeddedResolution_ChartPushforward_le_length_of_le_length
import Theorems.hex_cd.hex_8c.Thm_FunctorialResolution_EmbeddedResolution_ChartPushforward_lt_length_of_lt_length
import Theorems.hex_43.hex_6b.Thm_FunctorialResolution_EmbeddedResolution_ChartPushforward_inl_totalSpaceIso_hom
import Theorems.hex_85.hex_b5.Thm_FunctorialResolution_EmbeddedResolution_ChartPushforward_inr_totalSpaceIso_hom
import Theorems.hex_5b.hex_3f.Thm_FunctorialResolution_EmbeddedResolution_ChartPushforward_comap_totalCenter
import Theorems.hex_f8.hex_7d.Thm_FunctorialResolution_EmbeddedResolution_ChartPushforward_strictTransformIso_zero_hom_comp_strictTransformZeroIso_hom
import Theorems.hex_14.hex_82.Thm_FunctorialResolution_EmbeddedResolution_EmbeddedBlowupSequence_detachedCoprodInl_inr_totalTransition
import Theorems.hex_cf.hex_0c.Thm_FunctorialResolution_EmbeddedResolution_EmbeddedBlowupSequence_detachedCoprodInl_inr_totalTransition_assoc
import Theorems.hex_de.hex_5f.Thm_FunctorialResolution_EmbeddedResolution_EmbeddedBlowupSequence_detachedCoprodInr_inr_totalTransition
import Theorems.hex_f6.hex_1e.Thm_FunctorialResolution_EmbeddedResolution_EmbeddedBlowupSequence_detachedCoprodInr_inr_totalTransition_assoc
import Theorems.hex_cc.hex_70.Thm_FunctorialResolution_EmbeddedResolution_EmbeddedBlowupSequence_detachedCoprod_succ_hom_ext
import Theorems.hex_69.hex_17.Thm_FunctorialResolution_EmbeddedResolution_EmbeddedBlowupSequence_inl_totalSpaceZeroIso_hom
import Theorems.hex_af.hex_16.Thm_FunctorialResolution_EmbeddedResolution_EmbeddedBlowupSequence_inl_totalTransition_assoc
import Theorems.hex_e7.hex_e4.Thm_FunctorialResolution_EmbeddedResolution_EmbeddedBlowupSequence_inl_totalTransition_eq_strictTransformMap_inl
import Theorems.hex_a9.hex_84.Thm_FunctorialResolution_EmbeddedResolution_inducedBlowups_blowupMorphism

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [reassoc] FunctorialResolution.EmbeddedResolution.ChartPushforward.inl_totalSpaceIso_hom
attribute [reassoc] FunctorialResolution.EmbeddedResolution.ChartPushforward.inr_totalSpaceIso_hom
section
universe u
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
noncomputable section
namespace FunctorialResolution.EmbeddedResolution
namespace ChartPushforward
variable {k : Type u} [Field k] [CharZero k] {Y : Scheme.{u}} [AlgebraicGeometry.IsAffine Y]
  {pY : Y ⟶ Spec (CommRingCat.of k)} [AlgebraicGeometry.LocallyOfFiniteType pY]
  {S S' : EmbeddedBlowupSequence k Y pY}
private theorem totalSpaceIso_hom_totalTransition (P : ChartPushforward S S')
    [AlgebraicGeometry.IsReduced Y] (i : ℕ) (hi : i < S'.length) :
    (P.totalSpaceIso (i + 1) hi).hom ≫ S'.totalTransition i
      = S.totalTransition i ≫ (P.totalSpaceIso i hi.le).hom := by
  have hLeft :
      S.detachedCoprodInl i ≫ (P.inactiveTotalIso (i + 1) hi).hom =
        (P.inactiveTotalIso i hi.le).hom ≫ S'.detachedCoprodInl i :=
    P.exists_iso_detachedCoprod_compatible.choose_spec.2.1 i hi
  have hRight :
      S.detachedCoprodInr i ≫ (P.inactiveTotalIso (i + 1) hi).hom =
        (P.detachedSchemeIso i hi).hom ≫ S'.detachedCoprodInr i :=
    P.exists_iso_detachedCoprod_compatible.choose_spec.2.2 i hi
  have hDetached :
      (P.detachedSchemeIso i hi).hom ≫ S'.detachedι i =
        S.detachedι i ≫ (P.strictTransformIso i hi.le).hom :=
    (P.exists_iso_detachedScheme i hi).choose_spec
  refine coprod.hom_ext ?_ ?_
  · rw [P.inl_totalSpaceIso_hom_assoc (i + 1) hi, S'.inl_totalTransition_eq_strictTransformMap_inl i, S.inl_totalTransition_assoc i,
      P.inl_totalSpaceIso_hom i hi.le]
    exact (reassoc_of% (_root_.FunctorialResolution.EmbeddedResolution.ChartPushforward.strictTransformIso_hom_comp_strictTransformMap P i hi)) _
  · refine S.detachedCoprod_succ_hom_ext i ?_ ?_
    · rw [P.inr_totalSpaceIso_hom_assoc (i + 1) hi, (reassoc_of% hLeft),
        S'.detachedCoprodInl_inr_totalTransition i, S.detachedCoprodInl_inr_totalTransition_assoc i,
        P.inr_totalSpaceIso_hom i hi.le]
    · rw [P.inr_totalSpaceIso_hom_assoc (i + 1) hi, (reassoc_of% hRight),
        S'.detachedCoprodInr_inr_totalTransition i, S.detachedCoprodInr_inr_totalTransition_assoc i,
        P.inl_totalSpaceIso_hom i hi.le]
      exact (reassoc_of% hDetached) _
end ChartPushforward
end FunctorialResolution.EmbeddedResolution
end
end

set_option autoImplicit false
universe u
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
noncomputable section
open FunctorialResolution FunctorialResolution.EmbeddedResolution
open FunctorialResolution.EmbeddedResolution.ChartPushforward
variable {k : Type u} [Field k] [CharZero k] {Y : Scheme.{u}} [AlgebraicGeometry.IsAffine Y]
  {pY : Y ⟶ Spec (CommRingCat.of k)} [AlgebraicGeometry.LocallyOfFiniteType pY]
  {S S' : EmbeddedBlowupSequence k Y pY}
namespace FunctorialResolution.EmbeddedResolution.ChartPushforward
theorem _root_.solution (P : ChartPushforward S S') [AlgebraicGeometry.IsReduced Y]
    (h : S.TransitionsAreBlowups) (h' : S'.TransitionsAreBlowups) :
    (S.inducedBlowups h).Isomorphic (S'.inducedBlowups h') := by
  refine ⟨P.len_eq, fun i hi => P.totalSpaceIso i (P.le_length_of_le_length hi), ?_, ?_, ?_⟩
  · show (P.totalSpaceIso 0 (Nat.zero_le _)).hom ≫ S'.totalSpaceZeroIso.hom = S.totalSpaceZeroIso.hom
    refine coprod.hom_ext ?_ ?_
    · rw [P.inl_totalSpaceIso_hom_assoc 0 (Nat.zero_le _), S'.inl_totalSpaceZeroIso_hom,
        S.inl_totalSpaceZeroIso_hom]
      exact P.strictTransformIso_zero_hom_comp_strictTransformZeroIso_hom
    · have hB : IsInitial (S.detachedCoprod 0) := initialIsInitial
      exact hB.hom_ext _ _
  · intro i hi
    rw [inducedBlowups_blowupMorphism S' h' i, inducedBlowups_blowupMorphism S h i]
    exact P.totalSpaceIso_hom_totalTransition i (P.lt_length_of_lt_length hi)
  · intro i hi
    exact P.comap_totalCenter i (P.lt_length_of_lt_length hi)
end FunctorialResolution.EmbeddedResolution.ChartPushforward
