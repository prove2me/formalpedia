-- Prove2me | solution 1 for Formalism.MainNotions.G.WittFrameLocaliserOrders.first_key_plane_order
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T21:33:49.732892+00:00
-- url     : https://prove2.me/submissions/24e8fdb5-ad61-4bee-bb12-eaefac60fed7

import Definitions.hex_a4.hex_dc.Def_Formalism_SharpRestriction_GrowthBounds_SourceCleaning
import Definitions.hex_c2.hex_39.Def_Formalism_PolynomialDimension_DetMulEqSumAdjugate
import Definitions.hex_d6.hex_41.Def_Formalism_SubspaceCounting_ChoiceOfTopsRefined
import Definitions.hex_14.hex_35.Def_Formalism_GrowthSums_LemmaATwoFactList
import Definitions.hex_05.hex_84.Def_Formalism_PolynomialDimension_FinalNum
import Definitions.hex_ee.hex_26.Def_Formalism_SharpRestriction_GrowthBounds_WittFrameLocaliserOrders
import Theorems.hex_a1.hex_c8.Thm_Formalism_MainNotions_G_WittFrameLocaliserOrders_window_holds_even_tops
import Theorems.hex_88.hex_fd.Thm_Formalism_MainNotions_G_WittFrameLocaliserOrders_explicit_minor_order_positive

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
namespace Formalism.MainNotions.G.WittFrameLocaliserOrders
theorem _root_.solution : ExplicitMinorsOrderRemaining := by
  intro p n' r k _ _ O _ _ _ _ S hO hH Fr L₁ N₁ hV g g' hg hg' s hs hse c hc
  exact explicit_minor_order_positive S hH.2.2.1 hH.2.2.2.2 Fr g hg hg' s hse
    (window_holds_even_tops n' r Fr L₁ N₁ hV hH.2.2.2.2 (by have := hH.2.1; omega) (s.val : ℤ)) c
end Formalism.MainNotions.G.WittFrameLocaliserOrders
