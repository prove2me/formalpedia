-- Prove2me | Theorems.hex_46.hex_0d.Thm_P2M_FunctorialResolution_EmbeddedResolution_rangeOpens___comp_74d803bcd998
-- name    : P2M_FunctorialResolution_EmbeddedResolution_rangeOpens___comp_74d803bcd998
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T17:08:20.868237+00:00
-- url     : https://prove2.me/theorems/460d470d-a808-598a-a855-8bd23349a6c8
-- title:
--   P2 M Functorial Resolution Embedded Resolution range Opens   comp 74d803bcd998: P2 M Functorial Resolution Embedded Resolution range Opens   comp 74d803bcd998
-- statement:
--   The P2 M Functorial Resolution Embedded Resolution range Opens   comp 74d803bcd998 construction uses the P2 M Functorial Resolution Embedded Resolution range Opens   comp 74d803bcd998 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/ResolutionOfSingularities/EmbeddedResolution/IdealPrincipalization/OrderReduction/OrderCertificateDescent.lean#L29-L32
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/ResolutionOfSingularities/EmbeddedResolution/IdealPrincipalization/OrderReduction/OrderCertificateDescent.lean#L29-L32

import Mathlib
import Definitions.hex_16.hex_6c.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IdealPrincipalization_OrderReductionProperties
import Definitions.hex_29.hex_13.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IdealPrincipalization_ComapSubschemeIso
import Definitions.hex_0d.hex_95.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IdealPrincipalization_CertificateOpenRestriction
import Definitions.hex_4b.hex_ef.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IdealPrincipalization_PrincipalizationCertificate
import Definitions.hex_1d.hex_f0.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IdealPrincipalization_OrderReduction_CoverDescent
import Definitions.hex_c7.hex_46.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IdealPrincipalization_OrderReduction_MaxContactReduction
import Definitions.hex_6c.hex_c6.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IdealPrincipalization_OrderReduction_DescentHypotheses
import Definitions.hex_53.hex_24.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IdealPrincipalization_OrderReduction_OrderCertificateDescent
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
open FunctorialResolution FunctorialResolution.EmbeddedResolution
variable {A B C : Scheme.{u}}

theorem P2M_FunctorialResolution_EmbeddedResolution_rangeOpens___comp_74d803bcd998 (γ : A ⟶ B) (W : A.Opens) (h : IsOpenImmersion (W.ι ≫ γ))
    (f : B ⟶ C) :
    (rangeOpens γ W h).ι ≫ f = (isoRangeOpens γ W h).inv ≫ W.ι ≫ γ ≫ f := by sorry

alias «FunctorialResolution».«EmbeddedResolution».«rangeOpens_ι_comp» := P2M_FunctorialResolution_EmbeddedResolution_rangeOpens___comp_74d803bcd998
