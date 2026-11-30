-- Prove2me | Theorems.hex_0c.hex_3e.Thm_P2M_FunctorialResolution_EmbeddedResolution_OpenImmersionRestriction_smooth_subscheme__comp_of_eq_8c89315e9659
-- name    : P2M_FunctorialResolution_EmbeddedResolution_OpenImmersionRestriction_smooth_subscheme__comp_of_eq_8c89315e9659
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T15:04:16.65641+00:00
-- url     : https://prove2.me/theorems/0c3eeb75-196c-55d9-9386-c6ee5f8047ed
-- title:
--   P2 M Functorial Resolution Embedded Resolution Open Immersion Restriction smooth subscheme  comp of eq 8c89315e9659: P2 M Functorial Resolution Embedded Resolution Open Immersion Restriction smooth su
-- statement:
--   The P2 M Functorial Resolution Embedded Resolution Open Immersion Restriction smooth subscheme  comp of eq 8c89315e9659 construction uses the P2 M Functorial Resolution Embedded Resolution Open Immersion Restriction smooth subscheme  comp of eq 8c89315e9659 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/ResolutionOfSingularities/EmbeddedResolution/StrictTransformIsolation/VanishingIdealGeometry.lean#L313-L317
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/ResolutionOfSingularities/EmbeddedResolution/StrictTransformIsolation/VanishingIdealGeometry.lean#L313-L317

import Mathlib
import Definitions.hex_ce.hex_73.Def_Development_ResolutionOfSingularities_Foundations_Blowup_BlowupBasic
import Definitions.hex_08.hex_c9.Def_Development_ResolutionOfSingularities_Foundations_Blowup_BlowupProperties
import Definitions.hex_4d.hex_55.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IteratedBlowups_ClopenRestriction
import Definitions.hex_8e.hex_7c.Def_Development_ResolutionOfSingularities_EmbeddedResolution_StrictTransformCharts_CoordinateSubstitution
import Definitions.hex_59.hex_01.Def_Development_ResolutionOfSingularities_EmbeddedResolution_EtaleCoordinates_StrictNormalCrossings
import Definitions.hex_3b.hex_f8.Def_Development_ResolutionOfSingularities_EmbeddedResolution_EtaleCoordinates_SmoothCenterChart
import Definitions.hex_b7.hex_3c.Def_Development_ResolutionOfSingularities_EmbeddedResolution_DerivativeIdeal_CoordinateIdealOrderOne
import Definitions.hex_49.hex_ba.Def_Development_ResolutionOfSingularities_EmbeddedResolution_DerivativeIdeal_IdealSheafOrder
import Definitions.hex_30.hex_ad.Def_Development_ResolutionOfSingularities_EmbeddedResolution_DerivativeIdeal_OrderPullback
import Definitions.hex_05.hex_63.Def_Development_ResolutionOfSingularities_Foundations_Schemes_IdealSheafData
import Definitions.hex_a0.hex_93.Def_Development_ResolutionOfSingularities_EmbeddedResolution_StrictTransformIsolation_RestrictionToOpens
import Definitions.hex_f0.hex_a5.Def_Development_ResolutionOfSingularities_EmbeddedResolution_StrictTransformIsolation_VanishingIdealAssignment
import Definitions.hex_34.hex_96.Def_Development_ResolutionOfSingularities_EmbeddedResolution_StrictTransformIsolation_VanishingIdealGeometry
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
open FunctorialResolution FunctorialResolution.EmbeddedResolution FunctorialResolution.EmbeddedResolution.OpenImmersionRestriction

theorem P2M_FunctorialResolution_EmbeddedResolution_OpenImmersionRestriction_smooth_subscheme__comp_of_eq_8c89315e9659 {X S : Scheme.{u}} (f : X ⟶ S) {K K' : X.IdealSheafData}
    (h : K = K') (hsm : AlgebraicGeometry.Smooth (K'.subschemeι ≫ f)) :
    AlgebraicGeometry.Smooth (K.subschemeι ≫ f) := by sorry

alias «FunctorialResolution».«EmbeddedResolution».«OpenImmersionRestriction».«smooth_subschemeι_comp_of_eq» := P2M_FunctorialResolution_EmbeddedResolution_OpenImmersionRestriction_smooth_subscheme__comp_of_eq_8c89315e9659
