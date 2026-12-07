-- Prove2me | solution 1 for FunctorialResolution.isPrincipalizingSequence_of_idealBlowupSequence
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-07T20:48:25.792239+00:00
-- url     : https://prove2.me/submissions/98952206-5d6e-4c40-b3d0-9fb9dc683314

import Definitions.hex_1d.hex_3b.Def_Development_ResolutionOfSingularities_Statements
import Definitions.hex_c5.hex_11.Def_Development_ResolutionOfSingularities_EmbeddedResolution_HironakaTheorem
import Definitions.hex_e9.hex_50.Def_Development_ResolutionOfSingularities_EmbeddedResolution_StrictTransformCharts_StrictNormalCrossingsBlowup
import Definitions.hex_58.hex_f1.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IdealPrincipalization_FunctorialPrincipalization
import Definitions.hex_eb.hex_55.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IdealPrincipalization_MarkedBlowupSequence_IdealBlowupSequenceBoundary
import Definitions.hex_05.hex_63.Def_Development_ResolutionOfSingularities_Foundations_Schemes_IdealSheafData
import Definitions.hex_61.hex_d7.Def_Development_ResolutionOfSingularities_EmbeddedResolution_StrongResolution_PrincipalizationWithRadicalCenters
import Definitions.hex_90.hex_47.Def_Development_ResolutionOfSingularities_HasSimpleNormalCrossingsOfInStrictNormalCrossing
import Theorems.hex_33.hex_4d.Thm_FunctorialResolution_hasSimpleNormalCrossingsWith_of_hasStrictNormalCrossingsWith
import Theorems.hex_26.hex_92.Thm_FunctorialResolution_hasSimpleNormalCrossings_of_inStrictNormalCrossingPosition
import Theorems.hex_0b.hex_2f.Thm_P2M_RH_AlgebraicGeometry_Scheme_IdealSheafData_comap_mul_ffd4b47c5064b9ee
import Theorems.hex_0f.hex_27.Thm_FunctorialResolution_EmbeddedResolution_DivisorReduction_GoingUpInvariantOnOpen_succ
import Theorems.hex_20.hex_eb.Thm_FunctorialResolution_EmbeddedResolution_DivisorReduction_GoingUpInvariant_succ
import Theorems.hex_37.hex_1c.Thm_FunctorialResolution_EmbeddedResolution_IdealBlowupSequence_inStrictNormalCrossingPosition_boundary_of_isNoetherian
import Theorems.hex_ab.hex_cd.Thm_FunctorialResolution_EmbeddedResolution_IdealBlowupSequence_smooth_structureMorphism
import Theorems.hex_5b.hex_11.Thm_FunctorialResolution_EmbeddedResolution_MarkedBlowupSequenceData_IsPrefix_trans
import Theorems.hex_1f.hex_5c.Thm_FunctorialResolution_EmbeddedResolution_MarkedIdealWithBoundary_SameNontrivialBoundary_symm
import Theorems.hex_2d.hex_b5.Thm_FunctorialResolution_EmbeddedResolution_MarkedIdealWithBoundary_SameNontrivialBoundary_trans
import Theorems.hex_8f.hex_2e.Thm_FunctorialResolution_EmbeddedResolution_SequenceOfBlowups_Isomorphic_symm
import Theorems.hex_a0.hex_7b.Thm_FunctorialResolution_EmbeddedResolution_SequenceOfBlowups_Isomorphic_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
universe u
open FunctorialResolution
namespace FunctorialResolution
theorem _root_.solution {k : Type u} [Field k] {X : Scheme.{u}}
    {p : X ⟶ Spec (CommRingCat.of k)} [Smooth p] [LocallyOfFiniteType p] [QuasiCompact p]
    {I : X.IdealSheafData} {E : List X.IdealSheafData}
    (M : FunctorialResolution.EmbeddedResolution.IdealBlowupSequence p I E) (hE : FunctorialResolution.EmbeddedResolution.InStrictNormalCrossingPosition p E) (hM : M.lastIdeal = ⊤) :
    IsPrincipalizingSequence p I E (blowupSequenceOfIdealBlowupSequence M) := by
  have : AlgebraicGeometry.IsNoetherian X := FunctorialResolution.EmbeddedResolution.isNoetherian_of_locallyOfFiniteType p
  have key : ∀ i, i ≤ M.length →
      I.comap ((blowupSequenceOfIdealBlowupSequence M).structMap i) =
        (blowupSequenceOfIdealBlowupSequence M).exceptionalProduct i *
          (show ((blowupSequenceOfIdealBlowupSequence M).obj i).IdealSheafData from M.ideal i) := by
    intro i
    induction i with
    | zero =>
      intro _
      change _ = ⊤ * _
      rw [← Scheme.IdealSheafData.one_eq_top, one_mul]
      exact M.ideal_zero.symm
    | succ n ih =>
      intro hn
      have hlt : n < M.length := hn
      have hcomp : (blowupSequenceOfIdealBlowupSequence M).structMap (n + 1) =
          (blowupSequenceOfIdealBlowupSequence M).blowupMap n ≫ (blowupSequenceOfIdealBlowupSequence M).structMap n :=
        ((blowupSequenceOfIdealBlowupSequence M).structMap_down (Nat.le_succ n)).symm
      have hsucc : (M.center n).comap ((blowupSequenceOfIdealBlowupSequence M).blowupMap n) *
          (show ((blowupSequenceOfIdealBlowupSequence M).obj (n + 1)).IdealSheafData from M.ideal (n + 1)) =
          (show ((blowupSequenceOfIdealBlowupSequence M).obj n).IdealSheafData from M.ideal n).comap
            ((blowupSequenceOfIdealBlowupSequence M).blowupMap n) := M.ideal_succ n hlt
      rw [hcomp, Scheme.IdealSheafData.comap_comp, ih hlt.le, Scheme.IdealSheafData.comap_mul, ← hsucc,
        ← mul_assoc]
      rfl
  refine ⟨M.ideal, M.boundary, M.ideal_zero, M.boundary_zero, M.center_smooth,
    fun i hi => hasSimpleNormalCrossingsWith_of_hasStrictNormalCrossingsWith (M.center_snc i hi), M.ideal_vanishes,
    M.ideal_succ, M.boundary_succ, hM, ?_, fun i hi => M.smooth_structureMorphism i hi,
    fun i hi => hasSimpleNormalCrossings_of_inStrictNormalCrossingPosition (M.inStrictNormalCrossingPosition_boundary_of_isNoetherian hE i hi)⟩
  have hfin : (show ((blowupSequenceOfIdealBlowupSequence M).obj M.length).IdealSheafData from M.ideal M.length) = ⊤ := hM
  refine (key M.length le_rfl).trans ?_
  rw [hfin, ← Scheme.IdealSheafData.one_eq_top, mul_one]
  rfl
end FunctorialResolution
