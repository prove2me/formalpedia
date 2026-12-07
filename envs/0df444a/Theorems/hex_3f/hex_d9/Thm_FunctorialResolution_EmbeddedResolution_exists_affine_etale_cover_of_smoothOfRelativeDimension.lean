-- Prove2me | Theorems.hex_3f.hex_d9.Thm_FunctorialResolution_EmbeddedResolution_exists_affine_etale_cover_of_smoothOfRelativeDimension
-- name    : FunctorialResolution.EmbeddedResolution.exists_affine_etale_cover_of_smoothOfRelativeDimension
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-07T18:55:13.359149+00:00
-- url     : https://prove2.me/theorems/3fd9afb4-0c95-5d12-8c78-dfdc569ba13a
-- title:
--   Embedded Resolution: exists affine etale cover of smooth Of Relative Dimension
-- statement:
--   The Embedded Resolution construction uses the exists affine etale cover of smooth Of Relative Dimension property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/ResolutionOfSingularities/EmbeddedResolution/StrongResolution/GlobalResolutionFromAffine.lean#L161-L200
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/ResolutionOfSingularities/EmbeddedResolution/StrongResolution/GlobalResolutionFromAffine.lean#L161-L200

import Mathlib
import Definitions.hex_08.hex_c9.Def_Development_ResolutionOfSingularities_Foundations_Blowup_BlowupProperties
import Definitions.hex_4d.hex_55.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IteratedBlowups_ClopenRestriction
import Definitions.hex_f3.hex_6f.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IteratedBlowups_BlowupSequenceRelations
import Definitions.hex_9a.hex_11.Def_Development_ResolutionOfSingularities_EmbeddedResolution_ResolutionDescent_SubordinateAffineCover
import Definitions.hex_6b.hex_2b.Def_Development_ResolutionOfSingularities_EmbeddedResolution_ResolutionDescent_AffineResolutionRule
import Definitions.hex_6d.hex_3b.Def_Development_ResolutionOfSingularities_EmbeddedResolution_ResolutionDescent_EmbeddedResolutionRule
import Definitions.hex_88.hex_88.Def_Development_ResolutionOfSingularities_EmbeddedResolution_ResolutionDescent_AffineResolutionRuleCompatibility
import Definitions.hex_e6.hex_55.Def_Development_ResolutionOfSingularities_EmbeddedResolution_ResolutionDescent_BlowupSequenceFlatBaseChange
import Definitions.hex_a3.hex_bb.Def_Development_ResolutionOfSingularities_EmbeddedResolution_ResolutionDescent_GluedBlowupSequenceExistence
import Definitions.hex_9f.hex_19.Def_Development_ResolutionOfSingularities_EmbeddedResolution_ResolutionDescent_BlowupSequenceFlatDescent
import Definitions.hex_0f.hex_ab.Def_Development_ResolutionOfSingularities_EmbeddedResolution_AlgebraicPreliminaries_DisjointUnionOfOpens
import Definitions.hex_d0.hex_78.Def_Development_ResolutionOfSingularities_Foundations_BlowupUniversalProperty
import Definitions.hex_88.hex_bf.Def_Development_ResolutionOfSingularities_EmbeddedResolution_ResolutionOfSingularities
import Definitions.hex_25.hex_fd.Def_Development_ResolutionOfSingularities_EmbeddedResolution_ResolutionDescent_IsoBlowupRemovalBaseChange
import Definitions.hex_a9.hex_83.Def_Development_ResolutionOfSingularities_EmbeddedResolution_ResolutionDescent_PullbackBlowupSequenceIsomorphism
import Definitions.hex_16.hex_eb.Def_Development_ResolutionOfSingularities_EmbeddedResolution_ResolutionDescent_InducedRuleFieldExtension
import Definitions.hex_a3.hex_5e.Def_Development_ResolutionOfSingularities_EmbeddedResolution_ResolutionDescent_PullbackBlowupSequenceComposition
import Definitions.hex_a9.hex_7d.Def_Development_ResolutionOfSingularities_EmbeddedResolution_ResolutionDescent_PullbackUpToEmptyCenters
import Definitions.hex_98.hex_e2.Def_Development_ResolutionOfSingularities_EmbeddedResolution_AlgebraicPreliminaries_StandardSmoothCharts
import Definitions.hex_16.hex_6c.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IdealPrincipalization_OrderReductionProperties
import Definitions.hex_3e.hex_b5.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IdealPrincipalization_MonomialCase_CenterInvariant
import Definitions.hex_58.hex_f1.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IdealPrincipalization_FunctorialPrincipalization
import Definitions.hex_fc.hex_87.Def_Development_ResolutionOfSingularities_EmbeddedResolution_StrongResolution_EmbeddedBlowupSequence
import Definitions.hex_3b.hex_b8.Def_Development_ResolutionOfSingularities_EmbeddedResolution_StrongResolution_EmbeddedStrictTransform
import Definitions.hex_b8.hex_c5.Def_Development_ResolutionOfSingularities_EmbeddedResolution_StrongResolution_LocalResolutionData
import Definitions.hex_cc.hex_7b.Def_Development_ResolutionOfSingularities_EmbeddedResolution_StrongResolution_LocalResolutionCenters
import Definitions.hex_b5.hex_a2.Def_Development_ResolutionOfSingularities_EmbeddedResolution_StrongResolution_LocalResolutionDense
import Definitions.hex_19.hex_78.Def_Development_ResolutionOfSingularities_EmbeddedResolution_StrongResolution_LocalResolutionProper
import Definitions.hex_fd.hex_d1.Def_Development_ResolutionOfSingularities_EmbeddedResolution_StrongResolution_LocalResolutionStrictNormalCrossings
import Definitions.hex_cd.hex_08.Def_Development_ResolutionOfSingularities_EmbeddedResolution_StrongResolution_LocalResolutionSmooth
import Definitions.hex_8b.hex_00.Def_Development_ResolutionOfSingularities_EmbeddedResolution_StrongResolution_SequenceIsomorphism
import Definitions.hex_ec.hex_2d.Def_Development_ResolutionOfSingularities_EmbeddedResolution_StrongResolution_SmoothLocusIsomorphism
import Definitions.hex_ba.hex_be.Def_Development_ResolutionOfSingularities_EmbeddedResolution_StrongResolution_StrongResolution
import Definitions.hex_88.hex_8c.Def_Development_ResolutionOfSingularities_EmbeddedResolution_StrongResolution_GlobalResolutionFromAffine
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
universe u
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
noncomputable section
open FunctorialResolution FunctorialResolution.EmbeddedResolution

theorem FunctorialResolution.EmbeddedResolution.exists_affine_etale_cover_of_smoothOfRelativeDimension {k : Type u} [Field k]
    {X X' : Scheme.{u}}
    (f : X ⟶ Spec (CommRingCat.of k)) (f' : X' ⟶ Spec (CommRingCat.of k))
    [AlgebraicGeometry.LocallyOfFiniteType f] [AlgebraicGeometry.QuasiCompact f]
    [AlgebraicGeometry.IsReduced X]
    [AlgebraicGeometry.LocallyOfFiniteType f'] [AlgebraicGeometry.QuasiCompact f']
    [AlgebraicGeometry.IsReduced X']
    (φ : X' ⟶ X) (r : ℕ) [AlgebraicGeometry.SmoothOfRelativeDimension r φ]
    (hφ : φ ≫ f = f') :
    ∃ (W : Scheme.{u}) (q : W ⟶ Spec (CommRingCat.of k)) (c : W ⟶ X)
      (W' : Scheme.{u}) (q' : W' ⟶ Spec (CommRingCat.of k)) (c' : W' ⟶ X') (ψ : W' ⟶ W),
      AlgebraicGeometry.IsAffine W ∧ AlgebraicGeometry.IsReduced W ∧
        AlgebraicGeometry.LocallyOfFiniteType q ∧ AlgebraicGeometry.QuasiCompact q ∧
        AlgebraicGeometry.Etale c ∧ AlgebraicGeometry.Surjective c ∧ c ≫ f = q ∧
      AlgebraicGeometry.IsAffine W' ∧ AlgebraicGeometry.IsReduced W' ∧
        AlgebraicGeometry.LocallyOfFiniteType q' ∧ AlgebraicGeometry.QuasiCompact q' ∧
        AlgebraicGeometry.Etale c' ∧ AlgebraicGeometry.Surjective c' ∧ c' ≫ f' = q' ∧
      AlgebraicGeometry.SmoothOfRelativeDimension r ψ ∧ ψ ≫ c = c' ≫ φ ∧ ψ ≫ q = q' := by sorry
