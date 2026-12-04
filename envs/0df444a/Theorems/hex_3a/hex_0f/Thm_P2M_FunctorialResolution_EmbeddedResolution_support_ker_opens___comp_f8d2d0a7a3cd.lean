-- Prove2me | Theorems.hex_3a.hex_0f.Thm_P2M_FunctorialResolution_EmbeddedResolution_support_ker_opens___comp_f8d2d0a7a3cd
-- name    : P2M_FunctorialResolution_EmbeddedResolution_support_ker_opens___comp_f8d2d0a7a3cd
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T19:21:08.904824+00:00
-- url     : https://prove2.me/theorems/3a0fbaa8-4457-5b95-bc39-cec78566c6ed
-- title:
--   P2 M Functorial Resolution Embedded Resolution support ker opens   comp f8d2d0a7a3cd: P2 M Functorial Resolution Embedded Resolution support ker opens   comp f8d2d0a7a3cd
-- statement:
--   The P2 M Functorial Resolution Embedded Resolution support ker opens   comp f8d2d0a7a3cd construction uses the P2 M Functorial Resolution Embedded Resolution support ker opens   comp f8d2d0a7a3cd property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/ResolutionOfSingularities/EmbeddedResolution/IdealPrincipalization/DivisorReduction/ClopenStrictTransform.lean#L65-L80
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/ResolutionOfSingularities/EmbeddedResolution/IdealPrincipalization/DivisorReduction/ClopenStrictTransform.lean#L65-L80

import Mathlib
import Definitions.hex_83.hex_52.Def_Development_ResolutionOfSingularities_Foundations_Blowup_BlowupCoproduct
import Definitions.hex_3f.hex_68.Def_Development_ResolutionOfSingularities_Foundations_Blowup_BlowupExistence
import Definitions.hex_f8.hex_36.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IteratedBlowups_Saturation
import Definitions.hex_f3.hex_6f.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IteratedBlowups_BlowupSequenceRelations
import Definitions.hex_be.hex_8d.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IteratedBlowups_StrictTransform
import Definitions.hex_95.hex_22.Def_Development_ResolutionOfSingularities_Foundations_Blowup_StrictTransform
import Definitions.hex_13.hex_25.Def_Development_ResolutionOfSingularities_EmbeddedResolution_StrictTransformCharts_BlowupChartComputations
import Definitions.hex_28.hex_c7.Def_Development_ResolutionOfSingularities_EmbeddedResolution_StrictTransformCharts_StrictTransformSubscheme
import Definitions.hex_59.hex_01.Def_Development_ResolutionOfSingularities_EmbeddedResolution_EtaleCoordinates_StrictNormalCrossings
import Definitions.hex_cb.hex_22.Def_Development_ResolutionOfSingularities_EmbeddedResolution_AlgebraicPreliminaries_ClopenSubscheme
import Definitions.hex_05.hex_63.Def_Development_ResolutionOfSingularities_Foundations_Schemes_IdealSheafData
import Definitions.hex_16.hex_6c.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IdealPrincipalization_OrderReductionProperties
import Definitions.hex_7a.hex_03.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IdealPrincipalization_DivisorReduction_AmbientCenterImage
import Definitions.hex_bb.hex_e2.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IdealPrincipalization_DivisorReduction_ClopenStrictTransform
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

theorem P2M_FunctorialResolution_EmbeddedResolution_support_ker_opens___comp_f8d2d0a7a3cd {S Y : Scheme.{u}} (f : S ⟶ Y) [IsClosedImmersion f]
    (U : S.Opens) (hU : IsClosed (U : Set S)) :
    ((Scheme.Hom.ker (U.ι ≫ f)).support : Set Y) = ⇑f.base '' (U : Set S) := by sorry

alias «FunctorialResolution».«EmbeddedResolution».«support_ker_opens_ι_comp» := P2M_FunctorialResolution_EmbeddedResolution_support_ker_opens___comp_f8d2d0a7a3cd
