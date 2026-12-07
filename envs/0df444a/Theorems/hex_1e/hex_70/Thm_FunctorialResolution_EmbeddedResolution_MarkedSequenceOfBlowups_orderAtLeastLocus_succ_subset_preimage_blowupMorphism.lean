-- Prove2me | Theorems.hex_1e.hex_70.Thm_FunctorialResolution_EmbeddedResolution_MarkedSequenceOfBlowups_orderAtLeastLocus_succ_subset_preimage_blowupMorphism
-- name    : FunctorialResolution.EmbeddedResolution.MarkedSequenceOfBlowups.orderAtLeastLocus_succ_subset_preimage_blowupMorphism
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-07T18:31:09.412118+00:00
-- url     : https://prove2.me/theorems/1e700b6d-3e8c-5339-b092-35128cb9034b
-- title:
--   Marked Sequence Of Blowups: order At Least Locus succ subset preimage blowup Morphism
-- statement:
--   The Marked Sequence Of Blowups construction uses the order At Least Locus succ subset preimage blowup Morphism property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/ResolutionOfSingularities/EmbeddedResolution/IdealPrincipalization/MarkedOrderReduction/OrderAlongBlowupSequence.lean#L66-L76
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/ResolutionOfSingularities/EmbeddedResolution/IdealPrincipalization/MarkedOrderReduction/OrderAlongBlowupSequence.lean#L66-L76

import Mathlib
import Definitions.hex_9b.hex_6f.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IteratedBlowups_BlowupSequenceBasic
import Definitions.hex_95.hex_22.Def_Development_ResolutionOfSingularities_Foundations_Blowup_StrictTransform
import Definitions.hex_49.hex_ba.Def_Development_ResolutionOfSingularities_EmbeddedResolution_DerivativeIdeal_IdealSheafOrder
import Definitions.hex_e6.hex_55.Def_Development_ResolutionOfSingularities_EmbeddedResolution_ResolutionDescent_BlowupSequenceFlatBaseChange
import Definitions.hex_16.hex_6c.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IdealPrincipalization_OrderReductionProperties
import Definitions.hex_77.hex_93.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IdealPrincipalization_MonomialCase_MonomialGeometryHypotheses
import Definitions.hex_c5.hex_ab.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IdealPrincipalization_MarkedBlowupSequence_MarkedSequenceOfBlowups
import Definitions.hex_d0.hex_78.Def_Development_ResolutionOfSingularities_Foundations_BlowupUniversalProperty
import Definitions.hex_88.hex_bf.Def_Development_ResolutionOfSingularities_EmbeddedResolution_ResolutionOfSingularities
import Definitions.hex_5d.hex_71.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IdealPrincipalization_MarkedOrderReduction_OrderAlongBlowupSequence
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
open FunctorialResolution.EmbeddedResolution.MarkedSequenceOfBlowups

theorem FunctorialResolution.EmbeddedResolution.MarkedSequenceOfBlowups.orderAtLeastLocus_succ_subset_preimage_blowupMorphism (hgeom : OrderAtComapOffExceptionalLocus.{u})
    (T : MarkedIdealWithBoundary.{u}) (s : T.SequenceOfBlowups)
    (hval : ∀ i ≤ s.toSequenceOfBlowups.length, (T.transformAt s i).IsAdmissible)
    (i : ℕ) (hi : i < s.toSequenceOfBlowups.length) (c : ℕ) (hc : c ≤ T.mult) :
    orderAtLeastLocus (s.ideal (i + 1)) c ⊆
      ⇑(s.toSequenceOfBlowups.transitionMapSucc i) ⁻¹' orderAtLeastLocus (s.ideal i) c := by sorry
