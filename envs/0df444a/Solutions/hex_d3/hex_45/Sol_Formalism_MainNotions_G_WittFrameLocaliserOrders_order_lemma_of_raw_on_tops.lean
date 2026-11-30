-- Prove2me | solution 1 for Formalism.MainNotions.G.WittFrameLocaliserOrders.order_lemma_of_raw_on_tops
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T16:14:02.527489+00:00
-- url     : https://prove2.me/submissions/71b264c7-7253-4c7d-a598-b12add448f28

import Definitions.hex_a4.hex_dc.Def_Formalism_SharpRestriction_GrowthBounds_SourceCleaning
import Definitions.hex_c2.hex_39.Def_Formalism_PolynomialDimension_DetMulEqSumAdjugate
import Definitions.hex_d6.hex_41.Def_Formalism_SubspaceCounting_ChoiceOfTopsRefined
import Definitions.hex_14.hex_35.Def_Formalism_GrowthSums_LemmaATwoFactList
import Definitions.hex_05.hex_84.Def_Formalism_PolynomialDimension_FinalNum
import Definitions.hex_ee.hex_26.Def_Formalism_SharpRestriction_GrowthBounds_WittFrameLocaliserOrders
import Theorems.hex_d0.hex_fd.Thm_Formalism_MainNotions_G_WittFrameLocaliserOrders_localiser_vanishing_off_plane
import Theorems.hex_89.hex_67.Thm_Formalism_MainNotions_G_WittFrameLocaliserOrders_order_lemma_of_plane_coordinates
import Theorems.hex_33.hex_5e.Thm_P2M_Formalism_MainNotions_G_WittFrameLocaliserOrders_bc_claim__17130d318a61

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
namespace Formalism.MainNotions.G.WittFrameLocaliserOrders
theorem _root_.solution (D : Formalism.BasicNotions.D7) (hT : RawTermOnTops D) : Conclusion4 D :=
  order_lemma_of_plane_coordinates D (localiser_vanishing_off_plane D) hT (bc_claim' D)
end Formalism.MainNotions.G.WittFrameLocaliserOrders
