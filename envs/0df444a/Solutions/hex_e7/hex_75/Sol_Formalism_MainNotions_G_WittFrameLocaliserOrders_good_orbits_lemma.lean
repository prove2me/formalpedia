-- Prove2me | solution 1 for Formalism.MainNotions.G.WittFrameLocaliserOrders.good_orbits_lemma
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T22:09:10.84642+00:00
-- url     : https://prove2.me/submissions/348f7c7a-26ee-424a-929d-4e2c9dfd9c26

import Definitions.hex_a4.hex_dc.Def_Formalism_SharpRestriction_GrowthBounds_SourceCleaning
import Definitions.hex_c2.hex_39.Def_Formalism_PolynomialDimension_DetMulEqSumAdjugate
import Definitions.hex_d6.hex_41.Def_Formalism_SubspaceCounting_ChoiceOfTopsRefined
import Definitions.hex_14.hex_35.Def_Formalism_GrowthSums_LemmaATwoFactList
import Definitions.hex_05.hex_84.Def_Formalism_PolynomialDimension_FinalNum
import Definitions.hex_ee.hex_26.Def_Formalism_SharpRestriction_GrowthBounds_WittFrameLocaliserOrders
import Theorems.hex_97.hex_88.Thm_Formalism_MainNotions_G_WittFrameLocaliserOrders_orbit_lemma_of_frame_construction
import Theorems.hex_52.hex_10.Thm_Formalism_MainNotions_G_WittFrameLocaliserOrders_bf_restFrames

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset Classical
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.WittFrameLocaliserOrders
open Formalism.MainNotions.G Formalism.MainNotions.SourceCleaning
namespace Formalism.MainNotions.G.WittFrameLocaliserOrders
theorem _root_.solution (D : Formalism.BasicNotions.D7) : GoodOrbitPositions D := orbit_lemma_of_frame_construction D (bf_restFrames D)
end Formalism.MainNotions.G.WittFrameLocaliserOrders
