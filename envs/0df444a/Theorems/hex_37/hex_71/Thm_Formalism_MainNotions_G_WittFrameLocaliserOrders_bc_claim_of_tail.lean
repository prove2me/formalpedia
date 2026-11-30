-- Prove2me | Theorems.hex_37.hex_71.Thm_Formalism_MainNotions_G_WittFrameLocaliserOrders_bc_claim_of_tail
-- name    : Formalism.MainNotions.G.WittFrameLocaliserOrders.bc_claim_of_tail
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T19:55:19.025246+00:00
-- url     : https://prove2.me/theorems/3771da9a-6a2f-5759-b320-aa7b8e53a70e
-- title:
--   Witt Frame Localiser Orders: bc claim of tail
-- statement:
--   The Witt Frame Localiser Orders construction uses the bc claim of tail property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/WittFrameLocaliserOrders.lean#L4525-L4679
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/WittFrameLocaliserOrders.lean#L4525-L4679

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
open MvPolynomial Finset Classical Pointwise
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.WittFrameLocaliserOrders
open Formalism.MainNotions.G Formalism.MainNotions.SourceCleaning

theorem Formalism.MainNotions.G.WittFrameLocaliserOrders.bc_claim_of_tail (D : Formalism.BasicNotions.D7) (hL : Conclusion2 D) (hK : PointsLemma D) (hT : bc_RestTail D) : DifferenceClaimInCoordinates D := by sorry
