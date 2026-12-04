-- Prove2me | solution 1 for FunctorialResolution.EmbeddedResolution.MarkedBlowupSequenceData.isMarked_toBlowupSequenceData
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T16:23:09.229971+00:00
-- url     : https://prove2.me/submissions/c3e4a1b0-2835-4524-8e36-d1f089f83639

import Mathlib
import Definitions.hex_ce.hex_73.Def_Development_ResolutionOfSingularities_Foundations_Blowup_BlowupBasic
import Definitions.hex_95.hex_22.Def_Development_ResolutionOfSingularities_Foundations_Blowup_StrictTransform
import Definitions.hex_59.hex_01.Def_Development_ResolutionOfSingularities_EmbeddedResolution_EtaleCoordinates_StrictNormalCrossings
import Definitions.hex_49.hex_ba.Def_Development_ResolutionOfSingularities_EmbeddedResolution_DerivativeIdeal_IdealSheafOrder
import Definitions.hex_a7.hex_dc.Def_Development_ResolutionOfSingularities_EmbeddedResolution_AlgebraicPreliminaries_SpanSingletonProduct
import Definitions.hex_05.hex_63.Def_Development_ResolutionOfSingularities_Foundations_Schemes_IdealSheafData
import Definitions.hex_d8.hex_82.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IdealPrincipalization_MarkedBlowupSequence_BlowupSequenceData
import Definitions.hex_cb.hex_02.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IdealPrincipalization_MarkedBlowupSequence_IdealBlowupSequence
import Definitions.hex_c5.hex_ab.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IdealPrincipalization_MarkedBlowupSequence_MarkedSequenceOfBlowups
import Definitions.hex_e7.hex_c8.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IdealPrincipalization_MarkedBlowupSequence_SingleBlowup
import Definitions.hex_d0.hex_78.Def_Development_ResolutionOfSingularities_Foundations_BlowupUniversalProperty
import Definitions.hex_88.hex_bf.Def_Development_ResolutionOfSingularities_EmbeddedResolution_ResolutionOfSingularities
import Definitions.hex_e5.hex_41.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IdealPrincipalization_MarkedBlowupSequence_ControlledTransform
import Theorems.hex_65.hex_6b.Thm_FunctorialResolution_EmbeddedResolution_MarkedBlowupSequenceData_projectionToBase_eq_toBlowupSequenceData_projectionToBase
import Theorems.hex_13.hex_03.Thm_FunctorialResolution_EmbeddedResolution_MarkedBlowupSequenceData_toBlowupSequenceData_controlledTransform_eq
import Theorems.hex_cc.hex_7d.Thm_FunctorialResolution_EmbeddedResolution_MarkedBlowupSequenceData_toBlowupSequenceData_boundary_eq_boundary_of_le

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
noncomputable section
open FunctorialResolution FunctorialResolution.EmbeddedResolution
open FunctorialResolution.EmbeddedResolution.MarkedBlowupSequenceData
namespace FunctorialResolution.EmbeddedResolution.MarkedBlowupSequenceData
theorem _root_.solution {k : Type u} [Field k] {X : Scheme.{u}}
    {p : X ⟶ Spec (CommRingCat.of k)} {I : X.IdealSheafData} {m : ℕ}
    {E : List X.IdealSheafData} (s : MarkedBlowupSequenceData p I m E) :
    s.toBlowupSequenceData.IsMarked p I m E := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro i hi
    refine ⟨s.ideal (i + 1), ?_⟩
    rw [s.toBlowupSequenceData_controlledTransform_eq i (le_of_lt hi)]
    exact s.ideal_succ i hi
  · intro i hi
    rw [s.toBlowupSequenceData_controlledTransform_eq i (le_of_lt hi)]
    exact s.center_order i hi
  · intro i hi
    have h := s.center_smooth i hi
    rw [s.projectionToBase_eq_toBlowupSequenceData_projectionToBase i] at h
    exact h
  · intro i hi
    have h := s.center_snc i hi
    rw [s.projectionToBase_eq_toBlowupSequenceData_projectionToBase i] at h
    rw [s.toBlowupSequenceData_boundary_eq_boundary_of_le i (le_of_lt hi)]
    exact h
end FunctorialResolution.EmbeddedResolution.MarkedBlowupSequenceData
