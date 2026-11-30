-- Prove2me | Theorems.hex_3e.hex_ea.Thm_Formalism_MainNotions_G_WittFrameLocaliserOrders_localiser_vanishing_of_distinct_planes
-- name    : Formalism.MainNotions.G.WittFrameLocaliserOrders.localiser_vanishing_of_distinct_planes
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T19:55:42.864635+00:00
-- url     : https://prove2.me/theorems/3eea8ed8-3c89-5315-9133-b2eb71effbbd
-- title:
--   Witt Frame Localiser Orders: localiser vanishing of distinct planes
-- statement:
--   The Witt Frame Localiser Orders construction uses the localiser vanishing of distinct planes property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/WittFrameLocaliserOrders.lean#L570-L685
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/WittFrameLocaliserOrders.lean#L570-L685

import Definitions.hex_a4.hex_dc.Def_Formalism_SharpRestriction_GrowthBounds_SourceCleaning
import Definitions.hex_c2.hex_39.Def_Formalism_PolynomialDimension_DetMulEqSumAdjugate
import Definitions.hex_d6.hex_41.Def_Formalism_SubspaceCounting_ChoiceOfTopsRefined
import Definitions.hex_14.hex_35.Def_Formalism_GrowthSums_LemmaATwoFactList
import Definitions.hex_05.hex_84.Def_Formalism_PolynomialDimension_FinalNum
import Definitions.hex_ee.hex_26.Def_Formalism_SharpRestriction_GrowthBounds_WittFrameLocaliserOrders
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial Finset Classical
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.WittFrameLocaliserOrders
open Formalism.MainNotions.G Formalism.MainNotions.SourceCleaning

theorem Formalism.MainNotions.G.WittFrameLocaliserOrders.localiser_vanishing_of_distinct_planes (D : Formalism.BasicNotions.D7) (hPl : LocaliserNonzeroOffPlane) : Conclusion1 D := by sorry
