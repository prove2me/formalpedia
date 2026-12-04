-- Prove2me | solution 1 for FunctorialResolution.EmbeddedResolution.pullbackOfEmptySequence_of_isPullbackSequenceOfBlowups
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T18:29:48.377631+00:00
-- url     : https://prove2.me/submissions/6f7300bd-73e9-4519-b9a8-8eab0011391e

import Mathlib
import Definitions.hex_08.hex_c9.Def_Development_ResolutionOfSingularities_Foundations_Blowup_BlowupProperties
import Definitions.hex_4d.hex_55.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IteratedBlowups_ClopenRestriction
import Definitions.hex_9b.hex_6f.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IteratedBlowups_BlowupSequenceBasic
import Definitions.hex_49.hex_ba.Def_Development_ResolutionOfSingularities_EmbeddedResolution_DerivativeIdeal_IdealSheafOrder
import Definitions.hex_16.hex_6c.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IdealPrincipalization_OrderReductionProperties
import Definitions.hex_56.hex_c2.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IdealPrincipalization_DimensionRecursion
import Definitions.hex_ed.hex_12.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IdealPrincipalization_DivisorReduction_SmoothPullbackCompatibility
import Definitions.hex_b3.hex_58.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IdealPrincipalization_DivisorReduction_EmptyPulledBackCenter
import Definitions.hex_0a.hex_63.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IdealPrincipalization_DivisorReduction_SmoothBaseChangeOnDivisor
import Definitions.hex_dd.hex_4a.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IdealPrincipalization_DivisorReduction_DivisorReductionSequence
import Definitions.hex_94.hex_d5.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IdealPrincipalization_DivisorReduction_AmbientBlowupSequence
import Definitions.hex_a2.hex_53.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IdealPrincipalization_DivisorReduction_LowerBoundaryData
import Definitions.hex_ee.hex_f9.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IdealPrincipalization_CanonicalPrincipalization
import Definitions.hex_37.hex_a1.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IdealPrincipalization_MarkedOrderReduction_SequenceOfBlowupsPullback
import Definitions.hex_d8.hex_82.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IdealPrincipalization_MarkedBlowupSequence_BlowupSequenceData
import Definitions.hex_cb.hex_02.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IdealPrincipalization_MarkedBlowupSequence_IdealBlowupSequence
import Definitions.hex_c5.hex_ab.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IdealPrincipalization_MarkedBlowupSequence_MarkedSequenceOfBlowups
import Definitions.hex_d0.hex_78.Def_Development_ResolutionOfSingularities_Foundations_BlowupUniversalProperty
import Definitions.hex_88.hex_bf.Def_Development_ResolutionOfSingularities_EmbeddedResolution_ResolutionOfSingularities
import Definitions.hex_bd.hex_76.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IdealPrincipalization_DivisorReduction_LowerDimensionSmoothPullback
import Theorems.hex_52.hex_9a.Thm_FunctorialResolution_EmbeddedResolution_isPullbackSequenceOfBlowups_of_length_eq_zero
import Theorems.hex_a4.hex_60.Thm_FunctorialResolution_EmbeddedResolution_isPullbackBlowupSequence_ofMarkedSequence

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
universe u
open CategoryTheory AlgebraicGeometry
open FunctorialResolution FunctorialResolution.EmbeddedResolution
namespace FunctorialResolution.EmbeddedResolution
theorem _root_.solution (hres : FunctorialResolution.Blowup.StrictTransformIsBlowupOfClosedSubscheme.{u})
    (L : PrincipalizationAssignment.{u}) (j : ℕ)
    (hdel : ∀ (T : MarkedIdealWithBoundary.{u}) (_hV : T.IsAdmissible) (_hj : j < T.boundary.length)
      (Y : Scheme.{u})
      (q : Y ⟶ Spec (CommRingCat.of T.base)) (h : Y ⟶ T.scheme) [AlgebraicGeometry.Smooth h],
      h ≫ T.structMap = q →
      ∀ (E' : List Y.IdealSheafData),
        ((T.pullbackAlong Y q h).withBoundary E').IsAdmissible →
        (orderAtLeastLocus T.ideal T.mult).Nonempty →
        orderAtLeastLocus ((T.pullbackAlong Y q h).withBoundary E').ideal T.mult = ∅ →
        ∀ (B' : SequenceOfBlowups Y), B'.length = 0 →
          IsPullbackBlowupSequence h B' (((canonicalAlgorithmRules hres).divisorFamily L j T).toSequenceOfBlowups)) :
    DivisorReduction.IsPullbackSeqOfEmptyBlowupSeq hres L j :=
  { isPullbackSeq_of_coSupport_empty := hdel
    isPullbackSeq_of_length_eq_zero := fun X X' φ B' B hB' hB =>
      isPullbackSequenceOfBlowups_of_length_eq_zero X X' φ B' B hB' hB
    isPullbackSeq_ofMarkedSeq := fun A B φ sA sB hs =>
      isPullbackBlowupSequence_ofMarkedSequence A B φ sA sB hs }
end FunctorialResolution.EmbeddedResolution
