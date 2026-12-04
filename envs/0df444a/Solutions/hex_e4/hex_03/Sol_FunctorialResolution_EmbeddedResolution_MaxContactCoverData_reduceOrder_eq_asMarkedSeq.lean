-- Prove2me | solution 1 for FunctorialResolution.EmbeddedResolution.MaxContactCoverData.reduceOrder_eq_asMarkedSeq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T15:41:52.737127+00:00
-- url     : https://prove2.me/submissions/3ee16076-91a5-4796-a33b-23151dcbe618

import Mathlib
import Definitions.hex_f3.hex_6f.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IteratedBlowups_BlowupSequenceRelations
import Definitions.hex_49.hex_ba.Def_Development_ResolutionOfSingularities_EmbeddedResolution_DerivativeIdeal_IdealSheafOrder
import Definitions.hex_0f.hex_ab.Def_Development_ResolutionOfSingularities_EmbeddedResolution_AlgebraicPreliminaries_DisjointUnionOfOpens
import Definitions.hex_3b.hex_ce.Def_Development_ResolutionOfSingularities_EmbeddedResolution_MaximalContactHypersurfaces_TunedSheaf
import Definitions.hex_cb.hex_b7.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IdealPrincipalization_MarkedOrderReduction_OrderReductionAlgorithm
import Definitions.hex_c7.hex_46.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IdealPrincipalization_OrderReduction_MaxContactReduction
import Definitions.hex_d8.hex_82.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IdealPrincipalization_MarkedBlowupSequence_BlowupSequenceData
import Definitions.hex_c0.hex_78.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IdealPrincipalization_MarkedBlowupSequence_Append
import Definitions.hex_e5.hex_41.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IdealPrincipalization_MarkedBlowupSequence_ControlledTransform
import Definitions.hex_cb.hex_02.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IdealPrincipalization_MarkedBlowupSequence_IdealBlowupSequence
import Definitions.hex_c5.hex_ab.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IdealPrincipalization_MarkedBlowupSequence_MarkedSequenceOfBlowups
import Definitions.hex_d0.hex_78.Def_Development_ResolutionOfSingularities_Foundations_BlowupUniversalProperty
import Definitions.hex_88.hex_bf.Def_Development_ResolutionOfSingularities_EmbeddedResolution_ResolutionOfSingularities
import Definitions.hex_d9.hex_b1.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IdealPrincipalization_OrderReduction_DerivedAndCoverTriples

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
open scoped Classical
open FunctorialResolution FunctorialResolution.EmbeddedResolution
open FunctorialResolution.EmbeddedResolution.MaxContactCoverData
namespace FunctorialResolution.EmbeddedResolution.MaxContactCoverData
theorem _root_.solution (hinv : ComapIsoInvariance.{u}) (T : MarkedIdealWithBoundary.{u})
    (rc : ∀ S : MarkedIdealWithBoundary.{u}, S.krullDimSucc ≤ T.krullDimSucc → ℕ → S.SequenceOfBlowups) (hv : T.IsAdmissible)
    (hne : orderAtLeastLocus T.ideal T.mult ≠ ∅)
    (htrim : (MaxContactReduction.dropTrivialBoundary T).IsAdmissible) (d : BlowupSequenceData T.scheme)
    (hd : MaxContactReduction.descendStrictPullback (MaxContactReduction.dropTrivialBoundary T)
        (coverTriple (MaxContactReduction.dropTrivialBoundary T) htrim)
        (coverMap (MaxContactReduction.dropTrivialBoundary T) htrim)
        (coverMarkedBlowupData (MaxContactReduction.dropTrivialBoundary T) htrim hinv rc) = some d) :
    MaxContactReduction.reduceOrder hinv T rc = MaxContactReduction.asMarkedSeq T d := by
  have key : MaxContactReduction.reduceOrderOfValid hinv T rc hv = MaxContactReduction.asMarkedSeq T d := by
    show (match MaxContactReduction.descendStrictPullback (MaxContactReduction.dropTrivialBoundary T)
            (coverTriple (MaxContactReduction.dropTrivialBoundary T) htrim)
            (coverMap (MaxContactReduction.dropTrivialBoundary T) htrim)
            (coverMarkedBlowupData (MaxContactReduction.dropTrivialBoundary T) htrim hinv rc) with
          | some e => MaxContactReduction.asMarkedSeq T e
          | none => MaxContactReduction.emptyMarkedSeq T) = MaxContactReduction.asMarkedSeq T d
    rw [hd]
  unfold MaxContactReduction.reduceOrder
  rw [dif_pos hv, if_neg hne, key]
end FunctorialResolution.EmbeddedResolution.MaxContactCoverData
