-- Prove2me | solution 1 for FunctorialResolution.EmbeddedResolution.MarkedSequenceOfBlowups.nonzeroOnComponents_ideal_of_isAdmissible
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T15:56:29.365166+00:00
-- url     : https://prove2.me/submissions/94655540-97cb-4f35-8caa-2a69e739247d

import Mathlib
import Definitions.hex_0b.hex_87.Def_Development_ResolutionOfSingularities_Foundations_Blowup_BlowupIsoOffCenter
import Definitions.hex_a0.hex_79.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IteratedBlowups_CartierDivisorComponents
import Definitions.hex_9b.hex_6f.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IteratedBlowups_BlowupSequenceBasic
import Definitions.hex_95.hex_22.Def_Development_ResolutionOfSingularities_Foundations_Blowup_StrictTransform
import Definitions.hex_59.hex_01.Def_Development_ResolutionOfSingularities_EmbeddedResolution_EtaleCoordinates_StrictNormalCrossings
import Definitions.hex_49.hex_ba.Def_Development_ResolutionOfSingularities_EmbeddedResolution_DerivativeIdeal_IdealSheafOrder
import Definitions.hex_16.hex_6c.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IdealPrincipalization_OrderReductionProperties
import Definitions.hex_29.hex_13.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IdealPrincipalization_ComapSubschemeIso
import Definitions.hex_dd.hex_4a.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IdealPrincipalization_DivisorReduction_DivisorReductionSequence
import Definitions.hex_d8.hex_82.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IdealPrincipalization_MarkedBlowupSequence_BlowupSequenceData
import Definitions.hex_c5.hex_ab.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IdealPrincipalization_MarkedBlowupSequence_MarkedSequenceOfBlowups
import Definitions.hex_d0.hex_78.Def_Development_ResolutionOfSingularities_Foundations_BlowupUniversalProperty
import Definitions.hex_88.hex_bf.Def_Development_ResolutionOfSingularities_EmbeddedResolution_ResolutionOfSingularities
import Definitions.hex_48.hex_6c.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IdealPrincipalization_MarkedBlowupSequence_IrreducibleComponentsAlongSequence
import Theorems.hex_4f.hex_b7.Thm_FunctorialResolution_EmbeddedResolution_nonzeroOnComponents_comap_iso_hom
import Theorems.hex_c1.hex_12.Thm_FunctorialResolution_EmbeddedResolution_nonzeroOnComponents_of_pow_mul_eq_comap
import Theorems.hex_a5.hex_0e.Thm_FunctorialResolution_EmbeddedResolution_MarkedSequenceOfBlowups_exceptionalDivisor_eq
import Theorems.hex_52.hex_f6.Thm_FunctorialResolution_EmbeddedResolution_SequenceOfBlowups_isBlowupAlongIdealSheaf_blowupMorphism


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
universe u
open CategoryTheory AlgebraicGeometry TopologicalSpace
noncomputable section
open FunctorialResolution FunctorialResolution.EmbeddedResolution
open FunctorialResolution.EmbeddedResolution.MarkedSequenceOfBlowups
namespace FunctorialResolution.EmbeddedResolution.MarkedSequenceOfBlowups
theorem _root_.solution (hcart : EffectiveCartierSupportContainsNoComponent.{u})
    {T : MarkedIdealWithBoundary.{u}} (hT : T.IsAdmissible) (s : T.SequenceOfBlowups) :
    ∀ t : ℕ, t ≤ s.toSequenceOfBlowups.length → NonzeroOnComponents (s.ideal t) := by
  intro t
  induction t with
  | zero =>
    intro _
    rw [s.ideal_zero]
    exact nonzeroOnComponents_comap_iso_hom s.toSequenceOfBlowups.isoZero T.ideal hT.nonzeroOnComponents
  | succ n ih =>
    intro hn
    have hlt : n < s.toSequenceOfBlowups.length := hn
    refine nonzeroOnComponents_of_pow_mul_eq_comap hcart (s.toSequenceOfBlowups.transitionMapSucc n)
      (s.toSequenceOfBlowups.center n) (s.toSequenceOfBlowups.isBlowupAlongIdealSheaf_blowupMorphism n hlt) T.mult
      (s.ideal n) (s.ideal (n + 1)) ?_ (ih (Nat.le_of_lt hlt))
    have he : Blowup.exceptionalIdeal (s.toSequenceOfBlowups.transitionMapSucc n) (s.toSequenceOfBlowups.center n)
        = (s.toSequenceOfBlowups.center n).comap (s.toSequenceOfBlowups.transitionMapSucc n) := s.exceptionalDivisor_eq n
    rw [← he]
    exact s.ideal_succ n hlt
end FunctorialResolution.EmbeddedResolution.MarkedSequenceOfBlowups
