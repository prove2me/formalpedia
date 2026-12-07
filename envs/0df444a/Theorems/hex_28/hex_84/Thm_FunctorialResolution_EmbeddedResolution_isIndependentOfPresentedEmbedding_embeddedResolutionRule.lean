-- Prove2me | Theorems.hex_28.hex_84.Thm_FunctorialResolution_EmbeddedResolution_isIndependentOfPresentedEmbedding_embeddedResolutionRule
-- name    : FunctorialResolution.EmbeddedResolution.isIndependentOfPresentedEmbedding_embeddedResolutionRule
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T00:39:48.643954+00:00
-- url     : https://prove2.me/theorems/2884ac5d-2236-5c5c-8382-a97afad5bc59
-- title:
--   Embedded Resolution: is Independent Of Presented Embedding embedded Resolution Rule
-- statement:
--   The Embedded Resolution construction uses the is Independent Of Presented Embedding embedded Resolution Rule property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/ResolutionOfSingularities/EmbeddedResolution/ResolutionDescent/IndependenceOfEmbeddingHypotheses.lean#L26-L31
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/ResolutionOfSingularities/EmbeddedResolution/ResolutionDescent/IndependenceOfEmbeddingHypotheses.lean#L26-L31

import Mathlib
import Definitions.hex_d4.hex_c2.Def_Development_ResolutionOfSingularities_EmbeddedResolution_EtaleCoordinates_EtaleCoordinateCodimensionCriterion
import Definitions.hex_6b.hex_2b.Def_Development_ResolutionOfSingularities_EmbeddedResolution_ResolutionDescent_AffineResolutionRule
import Definitions.hex_56.hex_b7.Def_Development_ResolutionOfSingularities_EmbeddedResolution_ResolutionDescent_AffineSpaceOrigin
import Definitions.hex_ce.hex_15.Def_Development_ResolutionOfSingularities_EmbeddedResolution_ResolutionDescent_IndependenceOfEmbedding
import Definitions.hex_4d.hex_b3.Def_Development_ResolutionOfSingularities_EmbeddedResolution_ResolutionDescent_ClosedEmbeddingIntoAffineSpace
import Definitions.hex_58.hex_f1.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IdealPrincipalization_FunctorialPrincipalization
import Definitions.hex_fc.hex_87.Def_Development_ResolutionOfSingularities_EmbeddedResolution_StrongResolution_EmbeddedBlowupSequence
import Definitions.hex_35.hex_f0.Def_Development_ResolutionOfSingularities_EmbeddedResolution_ResolutionDescent_IndependenceOfEmbeddingHypotheses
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

theorem FunctorialResolution.EmbeddedResolution.isIndependentOfPresentedEmbedding_embeddedResolutionRule (Alg : PrincipalizationAlgorithm.{u})
    (hAlg : IsFunctorialPrincipalization Alg) (hw : TransitionsAreBlowupsForEmbeddings Alg) (hsm : AffineSpaceIsSmooth.{u})
    (hcmp : ClosedEmbeddingsRelatedByAutomorphism.{u}) :
    (embeddedResolutionRuleOfPrincipalization Alg hw).IsIndependentOfPresentedEmbedding := by sorry
