-- Prove2me | solution 1 for FunctorialResolution.EmbeddedResolution.MaxContactFunctoriality.center_support_nonempty
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T16:43:03.796775+00:00
-- url     : https://prove2.me/submissions/d25ec5ae-6242-4aff-8ae8-b8dd5bc0849d

import Mathlib
import Definitions.hex_08.hex_c9.Def_Development_ResolutionOfSingularities_Foundations_Blowup_BlowupProperties
import Definitions.hex_4d.hex_55.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IteratedBlowups_ClopenRestriction
import Definitions.hex_f3.hex_6f.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IteratedBlowups_BlowupSequenceRelations
import Definitions.hex_95.hex_22.Def_Development_ResolutionOfSingularities_Foundations_Blowup_StrictTransform
import Definitions.hex_49.hex_ba.Def_Development_ResolutionOfSingularities_EmbeddedResolution_DerivativeIdeal_IdealSheafOrder
import Definitions.hex_30.hex_ad.Def_Development_ResolutionOfSingularities_EmbeddedResolution_DerivativeIdeal_OrderPullback
import Definitions.hex_a3.hex_5e.Def_Development_ResolutionOfSingularities_EmbeddedResolution_ResolutionDescent_PullbackBlowupSequenceComposition
import Definitions.hex_3b.hex_ce.Def_Development_ResolutionOfSingularities_EmbeddedResolution_MaximalContactHypersurfaces_TunedSheaf
import Definitions.hex_16.hex_6c.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IdealPrincipalization_OrderReductionProperties
import Definitions.hex_c7.hex_46.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IdealPrincipalization_OrderReduction_MaxContactReduction
import Definitions.hex_6c.hex_c6.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IdealPrincipalization_OrderReduction_DescentHypotheses
import Definitions.hex_d9.hex_b1.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IdealPrincipalization_OrderReduction_DerivedAndCoverTriples
import Definitions.hex_fe.hex_ab.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IdealPrincipalization_OrderReduction_StrictPullbackBlowupSeq
import Definitions.hex_58.hex_f1.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IdealPrincipalization_FunctorialPrincipalization
import Definitions.hex_d8.hex_82.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IdealPrincipalization_MarkedBlowupSequence_BlowupSequenceData
import Definitions.hex_c0.hex_78.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IdealPrincipalization_MarkedBlowupSequence_Append
import Definitions.hex_e5.hex_41.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IdealPrincipalization_MarkedBlowupSequence_ControlledTransform
import Definitions.hex_cb.hex_02.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IdealPrincipalization_MarkedBlowupSequence_IdealBlowupSequence
import Definitions.hex_c5.hex_ab.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IdealPrincipalization_MarkedBlowupSequence_MarkedSequenceOfBlowups
import Definitions.hex_d0.hex_78.Def_Development_ResolutionOfSingularities_Foundations_BlowupUniversalProperty
import Definitions.hex_88.hex_bf.Def_Development_ResolutionOfSingularities_EmbeddedResolution_ResolutionOfSingularities
import Definitions.hex_74.hex_0b.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IdealPrincipalization_OrderReduction_MaxContactResolution
import Theorems.hex_05.hex_36.Thm_FunctorialResolution_EmbeddedResolution_MaxContactFunctoriality_exists_blowupSequenceData_isStrictPullback_cover
import Theorems.hex_ba.hex_8c.Thm_AlgebraicGeometry_Scheme_IdealSheafData_support_nonempty_iff_ne_top
import Theorems.hex_6b.hex_0e.Thm_FunctorialResolution_EmbeddedResolution_BlowupSequenceData_toMarkedBlowupSequenceData_toSequenceOfBlowups
import Theorems.hex_1a.hex_99.Thm_FunctorialResolution_EmbeddedResolution_IsStrictPullbackBlowupSeq_center_ne_top_of_forall_center_ne_top
import Theorems.hex_9a.hex_1d.Thm_FunctorialResolution_EmbeddedResolution_MaxContactCoverData_emptyMarkedSeq_length
import Theorems.hex_3d.hex_a7.Thm_FunctorialResolution_EmbeddedResolution_MaxContactReduction_reduceOrder_of_orderAtLeastLocus_eq_empty
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] FunctorialResolution.EmbeddedResolution.BlowupSequenceData.toMarkedBlowupSequenceData_toSequenceOfBlowups
attribute [local simp] FunctorialResolution.EmbeddedResolution.MaxContactCoverData.emptyMarkedSeq_length



set_option autoImplicit false
universe u
open CategoryTheory AlgebraicGeometry
open FunctorialResolution FunctorialResolution.EmbeddedResolution
open FunctorialResolution.EmbeddedResolution.MaxContactFunctoriality
variable (hinv : ComapIsoInvariance.{u}) (P : ℕ → Prop) (A : ℕ → PrincipalizationAssignment.{u})
  (B : PrincipalizationAssignment.{u})
namespace FunctorialResolution.EmbeddedResolution.MaxContactFunctoriality
theorem _root_.solution (hstar : CoverSequenceProperties hinv P A) (hd : DescentHypotheses hinv P A B)
    (T : MarkedIdealWithBoundary.{u}) (hv : T.IsAdmissible) (hdim : P T.krullDimSucc)
    (hord : ∀ x : ↥T.scheme, orderAt T.ideal x ≤ (T.mult : ℕ∞))
    (i : ℕ) (hi : i < (maxContactPrincipalization hinv A T).length) :
    (↑((maxContactPrincipalization hinv A T).center i).support :
      Set ↥((maxContactPrincipalization hinv A T).schemeAt i)).Nonempty := by
  by_cases hemp : orderAtLeastLocus T.ideal T.mult = ∅
  · exfalso
    have hb : maxContactPrincipalization hinv A T = MaxContactReduction.emptyMarkedSeq T :=
      MaxContactReduction.reduceOrder_of_orderAtLeastLocus_eq_empty hinv T (lowerDimensionalFamily A T) hv hemp
    rw [hb, MaxContactCoverData.emptyMarkedSeq_length] at hi
    exact Nat.not_lt_zero i hi
  · have h : OrderReductionHypotheses P T := ⟨hdim, hord, Set.nonempty_iff_ne_empty.mpr hemp, hv⟩
    obtain ⟨d, hm, hpb, heq⟩ := exists_blowupSequenceData_isStrictPullback_cover hinv P A B hstar hd T h
    have hstarseq : ∀ j : ℕ,
        j < (MaxContactCoverData.coverMarkedBlowupData (MaxContactReduction.dropTrivialBoundary T) (h.dropTrivialBoundary hd).valid hinv
              (lowerDimensionalFamily A (MaxContactReduction.dropTrivialBoundary T))).toBlowupSequenceData.toSequenceOfBlowups.length →
        (MaxContactCoverData.coverMarkedBlowupData (MaxContactReduction.dropTrivialBoundary T) (h.dropTrivialBoundary hd).valid hinv
              (lowerDimensionalFamily A (MaxContactReduction.dropTrivialBoundary T))).toBlowupSequenceData.toSequenceOfBlowups.center j ≠ ⊤ := by
      intro j hj
      rw [BlowupSequenceData.toSequenceOfBlowups_length] at hj
      exact hstar.center_ne_top (MaxContactReduction.dropTrivialBoundary T) (h.dropTrivialBoundary hd) j hj
    have hdseq := hpb.center_ne_top_of_forall_center_ne_top hstarseq
    rw [heq] at hi ⊢
    rw [BlowupSequenceData.toMarkedBlowupSequenceData_toSequenceOfBlowups] at hi ⊢
    exact (Scheme.IdealSheafData.support_nonempty_iff_ne_top _).mpr (hdseq i hi)
end FunctorialResolution.EmbeddedResolution.MaxContactFunctoriality
