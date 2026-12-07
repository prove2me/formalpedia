-- Prove2me | solution 1 for FunctorialResolution.EmbeddedResolution.isPullbackBlowupSequence_affineResolutionRuleOfPrincipalization_of_smooth
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-07T19:00:12.77759+00:00
-- url     : https://prove2.me/submissions/0bcb7da7-7893-4d7e-a0bb-20c603a22d7a

import Mathlib
import Definitions.hex_6b.hex_2b.Def_Development_ResolutionOfSingularities_EmbeddedResolution_ResolutionDescent_AffineResolutionRule
import Definitions.hex_4a.hex_84.Def_Development_ResolutionOfSingularities_EmbeddedResolution_ResolutionDescent_SmoothPullbackLocalAmbientEmbedding
import Definitions.hex_35.hex_f0.Def_Development_ResolutionOfSingularities_EmbeddedResolution_ResolutionDescent_IndependenceOfEmbeddingHypotheses
import Definitions.hex_2f.hex_e8.Def_Development_ResolutionOfSingularities_EmbeddedResolution_ResolutionDescent_EmbeddedResolutionRuleLocality
import Definitions.hex_6d.hex_3b.Def_Development_ResolutionOfSingularities_EmbeddedResolution_ResolutionDescent_EmbeddedResolutionRule
import Definitions.hex_98.hex_f5.Def_Development_ResolutionOfSingularities_EmbeddedResolution_ResolutionDescent_EmbeddedResolutionRuleOfPrincipalization
import Definitions.hex_19.hex_25.Def_Development_ResolutionOfSingularities_EmbeddedResolution_ResolutionDescent_GraphChartLocalAmbientEmbedding
import Definitions.hex_86.hex_ee.Def_Development_ResolutionOfSingularities_EmbeddedResolution_ResolutionDescent_SmoothPullbackGraphChart
import Definitions.hex_4d.hex_04.Def_Development_ResolutionOfSingularities_EmbeddedResolution_ResolutionDescent_PresentedSelection
import Definitions.hex_06.hex_17.Def_Development_ResolutionOfSingularities_EmbeddedResolution_ResolutionDescent_PresentedSelectionCompatibility
import Definitions.hex_58.hex_f1.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IdealPrincipalization_FunctorialPrincipalization
import Definitions.hex_fc.hex_87.Def_Development_ResolutionOfSingularities_EmbeddedResolution_StrongResolution_EmbeddedBlowupSequence
import Definitions.hex_3b.hex_b8.Def_Development_ResolutionOfSingularities_EmbeddedResolution_StrongResolution_EmbeddedStrictTransform
import Definitions.hex_d0.hex_78.Def_Development_ResolutionOfSingularities_Foundations_BlowupUniversalProperty
import Definitions.hex_88.hex_bf.Def_Development_ResolutionOfSingularities_EmbeddedResolution_ResolutionOfSingularities
import Definitions.hex_88.hex_88.Def_Development_ResolutionOfSingularities_EmbeddedResolution_ResolutionDescent_AffineResolutionRuleCompatibility
import Theorems.hex_a1.hex_df.Thm_FunctorialResolution_EmbeddedResolution_smoothPullbackHasLocalAmbientEmbedding_of_affineSpaceIsSmooth
import Theorems.hex_8e.hex_3e.Thm_FunctorialResolution_EmbeddedResolution_EmbeddedResolutionRule_toAffineResolutionRule_apply
import Theorems.hex_99.hex_40.Thm_FunctorialResolution_EmbeddedResolution_affineSpacePresentedSelection_selection
import Theorems.hex_8d.hex_63.Thm_FunctorialResolution_EmbeddedResolution_embeddedResolutionRule_isCompatibleWithSmoothAmbientMaps
import Theorems.hex_21.hex_90.Thm_FunctorialResolution_EmbeddedResolution_hasProperCenters_embeddedResolutionRuleOfPrincipalization
import Theorems.hex_28.hex_84.Thm_FunctorialResolution_EmbeddedResolution_isIndependentOfPresentedEmbedding_embeddedResolutionRule
import Theorems.hex_64.hex_74.Thm_FunctorialResolution_EmbeddedResolution_isPullbackBlowupSequence_presentedSelection_of_smooth
import Theorems.hex_d7.hex_84.Thm_FunctorialResolution_EmbeddedResolution_nilIsStrictNormalCrossingsOfSmooth
import Theorems.hex_e5.hex_2b.Thm_FunctorialResolution_EmbeddedResolution_toAffineResolutionRule_embeddedResolutionRuleOfPrincipalization
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] FunctorialResolution.EmbeddedResolution.EmbeddedResolutionRule.toAffineResolutionRule_apply
attribute [local simp] FunctorialResolution.EmbeddedResolution.affineSpacePresentedSelection_selection



set_option autoImplicit false
universe u
open CategoryTheory AlgebraicGeometry
open FunctorialResolution FunctorialResolution.EmbeddedResolution
namespace FunctorialResolution.EmbeddedResolution
theorem _root_.solution (A : PrincipalizationAlgorithm.{u})
    (hAlg : IsFunctorialPrincipalization A) (hw : TransitionsAreBlowupsForEmbeddings A)
    (hemb : AffineEmbedsIntoAffineSpace.{u}) (hsncE : NilIsStrictNormalCrossingsOnAffineSpace.{u})
    (hsm : AffineSpaceIsSmooth.{u}) (hex : EmbeddedPrincipalizationYieldsBlowups A hemb hsncE hsm)
    (hcmp : ClosedEmbeddingsRelatedByAutomorphism.{u})
    (k : Type u) [Field k] [CharZero k] (Y V : Scheme.{u})
    (pY : Y ⟶ Spec (CommRingCat.of k)) (pV : V ⟶ Spec (CommRingCat.of k))
    [AlgebraicGeometry.IsAffine Y] [AlgebraicGeometry.IsAffine V]
    [AlgebraicGeometry.IsReduced Y] [AlgebraicGeometry.IsReduced V]
    [AlgebraicGeometry.LocallyOfFiniteType pY] [AlgebraicGeometry.QuasiCompact pY]
    [AlgebraicGeometry.LocallyOfFiniteType pV] [AlgebraicGeometry.QuasiCompact pV]
    (u : V ⟶ Y) (r : ℕ) [AlgebraicGeometry.SmoothOfRelativeDimension r u]
    (hu : u ≫ pY = pV) :
    IsPullbackBlowupSequence u (affineResolutionRuleOfPrincipalization A hemb hsncE hsm hex k V pV)
      (affineResolutionRuleOfPrincipalization A hemb hsncE hsm hex k Y pY) := by
  have key := isPullbackBlowupSequence_presentedSelection_of_smooth (embeddedResolutionRuleOfPrincipalization A hw)
    (affineSpacePresentedSelection hemb hsncE hsm)
    (isIndependentOfPresentedEmbedding_embeddedResolutionRule A hAlg hw hsm hcmp)
    (embeddedResolutionRule_isCompatibleWithSmoothAmbientMaps A hAlg hw)
    (hasProperCenters_embeddedResolutionRuleOfPrincipalization A hw)
    (smoothPullbackHasLocalAmbientEmbedding_of_affineSpaceIsSmooth hsm) hsm nilIsStrictNormalCrossingsOfSmooth
    k Y V pY pV u r hu
  rw [affineSpacePresentedSelection_selection] at key
  rw [← toAffineResolutionRule_embeddedResolutionRuleOfPrincipalization A hw hemb hsncE hsm hex,
    EmbeddedResolutionRule.toAffineResolutionRule_apply, EmbeddedResolutionRule.toAffineResolutionRule_apply]
  exact key
end FunctorialResolution.EmbeddedResolution
