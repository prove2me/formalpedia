-- Prove2me | Theorems.hex_10.hex_e8.Thm_FunctorialResolution_EmbeddedResolution_MonomialCenter_centerInvariant_sortedIndices
-- name    : FunctorialResolution.EmbeddedResolution.MonomialCenter.centerInvariant_sortedIndices
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T15:03:30.320624+00:00
-- url     : https://prove2.me/theorems/10e887f9-7caa-5507-ad28-a6fba0db99cf
-- title:
--   Monomial Center: center Invariant sorted Indices
-- statement:
--   The Monomial Center construction uses the center Invariant sorted Indices property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/ResolutionOfSingularities/EmbeddedResolution/IdealPrincipalization/MonomialCase/CenterInvariant.lean#L62-L64
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/ResolutionOfSingularities/EmbeddedResolution/IdealPrincipalization/MonomialCase/CenterInvariant.lean#L62-L64

import Mathlib
import Definitions.hex_16.hex_6c.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IdealPrincipalization_OrderReductionProperties
import Definitions.hex_f8.hex_b0.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IdealPrincipalization_MonomialCase_MonomialPrincipalization
import Definitions.hex_cb.hex_02.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IdealPrincipalization_MarkedBlowupSequence_IdealBlowupSequence
import Definitions.hex_c5.hex_ab.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IdealPrincipalization_MarkedBlowupSequence_MarkedSequenceOfBlowups
import Definitions.hex_d0.hex_78.Def_Development_ResolutionOfSingularities_Foundations_BlowupUniversalProperty
import Definitions.hex_88.hex_bf.Def_Development_ResolutionOfSingularities_EmbeddedResolution_ResolutionOfSingularities
import Definitions.hex_3e.hex_b5.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IdealPrincipalization_MonomialCase_CenterInvariant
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
open FunctorialResolution.EmbeddedResolution.MonomialCenter

theorem FunctorialResolution.EmbeddedResolution.MonomialCenter.centerInvariant_sortedIndices {Y : Scheme.{u}} (I : Y.IdealSheafData) (m : ℕ)
    (L : List Y.IdealSheafData) :
    (centerInvariant I m L).sortedIndices = sortedIndices (lexMaxIndices I m L) := by sorry

attribute [defeq] FunctorialResolution.EmbeddedResolution.MonomialCenter.centerInvariant_sortedIndices
