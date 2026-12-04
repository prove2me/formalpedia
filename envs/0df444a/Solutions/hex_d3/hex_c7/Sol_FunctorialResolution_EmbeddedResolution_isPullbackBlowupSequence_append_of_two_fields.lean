-- Prove2me | solution 1 for FunctorialResolution.EmbeddedResolution.isPullbackBlowupSequence_append_of_two_fields
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T15:51:41.476285+00:00
-- url     : https://prove2.me/submissions/d28f974d-1da1-4ada-a7ad-bacd275e3061

import Mathlib
import Definitions.hex_ce.hex_73.Def_Development_ResolutionOfSingularities_Foundations_Blowup_BlowupBasic
import Definitions.hex_9b.hex_6f.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IteratedBlowups_BlowupSequenceBasic
import Definitions.hex_e6.hex_55.Def_Development_ResolutionOfSingularities_EmbeddedResolution_ResolutionDescent_BlowupSequenceFlatBaseChange
import Definitions.hex_05.hex_63.Def_Development_ResolutionOfSingularities_Foundations_Schemes_IdealSheafData
import Definitions.hex_d8.hex_82.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IdealPrincipalization_MarkedBlowupSequence_BlowupSequenceData
import Definitions.hex_c0.hex_78.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IdealPrincipalization_MarkedBlowupSequence_Append
import Definitions.hex_cb.hex_02.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IdealPrincipalization_MarkedBlowupSequence_IdealBlowupSequence
import Definitions.hex_c5.hex_ab.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IdealPrincipalization_MarkedBlowupSequence_MarkedSequenceOfBlowups
import Definitions.hex_d0.hex_78.Def_Development_ResolutionOfSingularities_Foundations_BlowupUniversalProperty
import Definitions.hex_88.hex_bf.Def_Development_ResolutionOfSingularities_EmbeddedResolution_ResolutionOfSingularities
import Definitions.hex_37.hex_a1.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IdealPrincipalization_MarkedOrderReduction_SequenceOfBlowupsPullback
import Theorems.hex_ee.hex_bf.Thm_FunctorialResolution_EmbeddedResolution_SequenceOfBlowupsPullback_isPullbackSequenceOfBlowups
import Theorems.hex_06.hex_d3.Thm_FunctorialResolution_EmbeddedResolution_MarkedSequenceOfBlowups_toMarkedSequence_toSequenceOfBlowups
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] FunctorialResolution.EmbeddedResolution.MarkedSequenceOfBlowups.toMarkedSequence_toSequenceOfBlowups



set_option autoImplicit false
universe u
open CategoryTheory AlgebraicGeometry CategoryTheory.Limits Opposite
noncomputable section
open FunctorialResolution FunctorialResolution.EmbeddedResolution
namespace FunctorialResolution.EmbeddedResolution
theorem _root_.solution {k k' : Type u} [Field k] [Field k']
    {X X' : Scheme.{u}} (φ : X' ⟶ X)
    {p : X ⟶ Spec (CommRingCat.of k)} {I : X.IdealSheafData} {m : ℕ}
    {E : List X.IdealSheafData}
    {p' : X' ⟶ Spec (CommRingCat.of k')} {I' : X'.IdealSheafData} {m' : ℕ}
    {E' : List X'.IdealSheafData}
    (S : MarkedBlowupSequenceData p I m E)
    (T : MarkedBlowupSequenceData (S.proj S.toBlowupSequenceData.length ≫ p) (S.ideal S.toBlowupSequenceData.length) m
      (S.boundary S.toBlowupSequenceData.length))
    (S' : MarkedBlowupSequenceData p' I' m' E')
    (T' : MarkedBlowupSequenceData (S'.proj S'.toBlowupSequenceData.length ≫ p') (S'.ideal S'.toBlowupSequenceData.length)
      m' (S'.boundary S'.toBlowupSequenceData.length))
    (hinv : ComapIsoInvariance.{u})
    (c : SequenceOfBlowupsPullback φ S'.toBlowupSequenceData.toSequenceOfBlowups S.toBlowupSequenceData.toSequenceOfBlowups)
    (e : SequenceOfBlowupsPullback c.lastMap T'.toBlowupSequenceData.toSequenceOfBlowups T.toBlowupSequenceData.toSequenceOfBlowups) :
    IsPullbackBlowupSequence φ (S'.append T' hinv).toMarkedSequenceOfBlowups.toSequenceOfBlowups
      (S.append T hinv).toMarkedSequenceOfBlowups.toSequenceOfBlowups := by
  have C : SequenceOfBlowupsPullback φ (S'.toBlowupSequenceData.append T'.toBlowupSequenceData).toSequenceOfBlowups
      (S.toBlowupSequenceData.append T.toBlowupSequenceData).toSequenceOfBlowups :=
    SequenceOfBlowupsPullback.concat S.toBlowupSequenceData T.toBlowupSequenceData S'.toBlowupSequenceData T'.toBlowupSequenceData c e
  have h1 : (S.append T hinv).toMarkedSequenceOfBlowups.toSequenceOfBlowups =
      (S.toBlowupSequenceData.append T.toBlowupSequenceData).toSequenceOfBlowups :=
    MarkedBlowupSequenceData.toMarkedSequence_toSequenceOfBlowups (S.append T hinv)
  have h2 : (S'.append T' hinv).toMarkedSequenceOfBlowups.toSequenceOfBlowups =
      (S'.toBlowupSequenceData.append T'.toBlowupSequenceData).toSequenceOfBlowups :=
    MarkedBlowupSequenceData.toMarkedSequence_toSequenceOfBlowups (S'.append T' hinv)
  rw [h1, h2]
  exact C.isPullbackSequenceOfBlowups
end FunctorialResolution.EmbeddedResolution
