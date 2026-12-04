-- Prove2me | Theorems.hex_41.hex_4e.Thm_FunctorialResolution_EmbeddedResolution_PrincipalizationIsoTransport_comapSubschemeIso_hom_comp
-- name    : FunctorialResolution.EmbeddedResolution.PrincipalizationIsoTransport.comapSubschemeIso_hom_comp
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T15:11:33.572237+00:00
-- url     : https://prove2.me/theorems/414ecb5c-1bf4-5434-b058-d9a845c07733
-- title:
--   Principalization Iso Transport: comap Subscheme Iso hom comp
-- statement:
--   The Principalization Iso Transport construction uses the comap Subscheme Iso hom comp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/ResolutionOfSingularities/EmbeddedResolution/IdealPrincipalization/ComapSubschemeIso.lean#L63-L65
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/ResolutionOfSingularities/EmbeddedResolution/IdealPrincipalization/ComapSubschemeIso.lean#L63-L65

import Mathlib
import Definitions.hex_3f.hex_68.Def_Development_ResolutionOfSingularities_Foundations_Blowup_BlowupExistence
import Definitions.hex_59.hex_01.Def_Development_ResolutionOfSingularities_EmbeddedResolution_EtaleCoordinates_StrictNormalCrossings
import Definitions.hex_49.hex_ba.Def_Development_ResolutionOfSingularities_EmbeddedResolution_DerivativeIdeal_IdealSheafOrder
import Definitions.hex_76.hex_09.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IdealPrincipalization_InvarianceUnderIsomorphism
import Definitions.hex_4b.hex_ef.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IdealPrincipalization_PrincipalizationCertificate
import Definitions.hex_4c.hex_d1.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IdealPrincipalization_MarkedBlowupSequence_IsoInvariance
import Definitions.hex_d0.hex_78.Def_Development_ResolutionOfSingularities_Foundations_BlowupUniversalProperty
import Definitions.hex_88.hex_bf.Def_Development_ResolutionOfSingularities_EmbeddedResolution_ResolutionOfSingularities
import Definitions.hex_29.hex_13.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IdealPrincipalization_ComapSubschemeIso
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
open FunctorialResolution.EmbeddedResolution.PrincipalizationIsoTransport

theorem FunctorialResolution.EmbeddedResolution.PrincipalizationIsoTransport.comapSubschemeIso_hom_comp {X Y : Scheme.{u}} (f : X ≅ Y) (I : Y.IdealSheafData) :
    (comapSubschemeIso f I).hom ≫ I.subschemeι = (I.comap f.hom).subschemeι ≫ f.hom := by sorry
