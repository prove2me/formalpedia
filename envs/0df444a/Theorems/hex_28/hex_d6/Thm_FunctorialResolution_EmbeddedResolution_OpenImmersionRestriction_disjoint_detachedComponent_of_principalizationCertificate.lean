-- Prove2me | Theorems.hex_28.hex_d6.Thm_FunctorialResolution_EmbeddedResolution_OpenImmersionRestriction_disjoint_detachedComponent_of_principalizationCertificate
-- name    : FunctorialResolution.EmbeddedResolution.OpenImmersionRestriction.disjoint_detachedComponent_of_principalizationCertificate
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T15:51:29.715123+00:00
-- url     : https://prove2.me/theorems/28d6ac44-d06a-5a2a-97ba-aa18ac4f01be
-- title:
--   Open Immersion Restriction: disjoint detached Component of principalization Certificate
-- statement:
--   The Open Immersion Restriction construction uses the disjoint detached Component of principalization Certificate property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/ResolutionOfSingularities/EmbeddedResolution/StrictTransformIsolation/ChartIsolation.lean#L84-L140
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/ResolutionOfSingularities/EmbeddedResolution/StrictTransformIsolation/ChartIsolation.lean#L84-L140

import Mathlib
import Definitions.hex_08.hex_c9.Def_Development_ResolutionOfSingularities_Foundations_Blowup_BlowupProperties
import Definitions.hex_4d.hex_55.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IteratedBlowups_ClopenRestriction
import Definitions.hex_49.hex_ba.Def_Development_ResolutionOfSingularities_EmbeddedResolution_DerivativeIdeal_IdealSheafOrder
import Definitions.hex_6d.hex_3b.Def_Development_ResolutionOfSingularities_EmbeddedResolution_ResolutionDescent_EmbeddedResolutionRule
import Definitions.hex_36.hex_60.Def_Development_ResolutionOfSingularities_EmbeddedResolution_AlgebraicPreliminaries_GenericPointImage
import Definitions.hex_a0.hex_93.Def_Development_ResolutionOfSingularities_EmbeddedResolution_StrictTransformIsolation_RestrictionToOpens
import Definitions.hex_3b.hex_ce.Def_Development_ResolutionOfSingularities_EmbeddedResolution_MaximalContactHypersurfaces_TunedSheaf
import Definitions.hex_16.hex_6c.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IdealPrincipalization_OrderReductionProperties
import Definitions.hex_4b.hex_ef.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IdealPrincipalization_PrincipalizationCertificate
import Definitions.hex_56.hex_c2.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IdealPrincipalization_DimensionRecursion
import Definitions.hex_ee.hex_f9.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IdealPrincipalization_CanonicalPrincipalization
import Definitions.hex_5d.hex_0f.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IdealPrincipalization_PrincipalizationConstruction
import Definitions.hex_58.hex_f1.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IdealPrincipalization_FunctorialPrincipalization
import Definitions.hex_cb.hex_02.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IdealPrincipalization_MarkedBlowupSequence_IdealBlowupSequence
import Definitions.hex_c5.hex_ab.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IdealPrincipalization_MarkedBlowupSequence_MarkedSequenceOfBlowups
import Definitions.hex_a3.hex_da.Def_Development_ResolutionOfSingularities_EmbeddedResolution_StrongResolution_DetachedLocus
import Definitions.hex_fc.hex_87.Def_Development_ResolutionOfSingularities_EmbeddedResolution_StrongResolution_EmbeddedBlowupSequence
import Definitions.hex_3b.hex_b8.Def_Development_ResolutionOfSingularities_EmbeddedResolution_StrongResolution_EmbeddedStrictTransform
import Definitions.hex_d0.hex_78.Def_Development_ResolutionOfSingularities_Foundations_BlowupUniversalProperty
import Definitions.hex_88.hex_bf.Def_Development_ResolutionOfSingularities_EmbeddedResolution_ResolutionOfSingularities
import Definitions.hex_59.hex_01.Def_Development_ResolutionOfSingularities_EmbeddedResolution_EtaleCoordinates_StrictNormalCrossings
import Definitions.hex_70.hex_5c.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IteratedBlowups_NoetherianBlowup
import Definitions.hex_dd.hex_4a.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IdealPrincipalization_DivisorReduction_DivisorReductionSequence
import Definitions.hex_cb.hex_b7.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IdealPrincipalization_MarkedOrderReduction_OrderReductionAlgorithm
import Definitions.hex_c7.hex_46.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IdealPrincipalization_OrderReduction_MaxContactReduction
import Definitions.hex_38.hex_d9.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IdealPrincipalization_MarkedBlowupSequence_AmbientEmbedding
import Definitions.hex_4c.hex_d1.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IdealPrincipalization_MarkedBlowupSequence_IsoInvariance
import Definitions.hex_75.hex_b4.Def_Development_ResolutionOfSingularities_EmbeddedResolution_StrictTransformIsolation_ChartIsolation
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
open FunctorialResolution.EmbeddedResolution.OpenImmersionRestriction

theorem FunctorialResolution.EmbeddedResolution.OpenImmersionRestriction.disjoint_detachedComponent_of_principalizationCertificate
    {V : VanishingAssignment.{u}} (hV : IdealSheafGeometryHypotheses V)
    {k : Type u} [Field k] [CharZero k] {Y : Scheme.{u}} [AlgebraicGeometry.IsAffine Y]
    {pY : Y ⟶ Spec (CommRingCat.of k)} [AlgebraicGeometry.LocallyOfFiniteType pY]
    (S : EmbeddedBlowupSequence k Y pY) (i : ℕ)
    [TopologicalSpace.NoetherianSpace ↥(S.strictTransform i)]
    (I : (S.schemeAt i).IdealSheafData) (Mem : Set ↥(S.schemeAt i))
    (hcl : Topology.IsClosedEmbedding ⇑(S.strictTransformι i).base)
    (hmem : ∀ C ∈ irreducibleComponents ↥(S.strictTransform i),
      ∀ ξ : ↥(S.strictTransform i), IsGenericPoint ξ C → ((S.strictTransformι i).base ξ) ∉ Mem)
    (hagree : ∀ C ∈ irreducibleComponents ↥(S.strictTransform i),
      ∀ ξ : ↥(S.strictTransform i), IsGenericPoint ξ C →
      ∀ hC : IsClosed (⇑(S.strictTransformι i).base '' C),
        AgreeNear I (V (S.schemeAt i) ⟨⇑(S.strictTransformι i).base '' C, hC⟩) ((S.strictTransformι i).base ξ) ∧
          orderAt I ((S.strictTransformι i).base ξ) = 1)
    (hcert : ∃ q : S.schemeAt i ⟶ Spec (CommRingCat.of k),
      PrincipalizationCertificate (S.schemeAt i) q I 1 Mem (S.ambientCenter i))
    {C₁ C₂ : Set ↥(S.strictTransform i)}
    (h₁ : C₁ ∈ S.detachedComponents i)
    (h₂ : C₂ ∈ irreducibleComponents ↥(S.strictTransform i))
    (h₂' : C₂ ∉ S.detachedComponents i) :
    Disjoint C₁ C₂ := by sorry
