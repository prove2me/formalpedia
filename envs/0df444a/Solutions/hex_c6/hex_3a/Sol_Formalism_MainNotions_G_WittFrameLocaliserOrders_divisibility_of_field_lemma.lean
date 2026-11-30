-- Prove2me | solution 1 for Formalism.MainNotions.G.WittFrameLocaliserOrders.divisibility_of_field_lemma
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T21:40:03.477773+00:00
-- url     : https://prove2.me/submissions/2dc89deb-5cc8-46d4-b170-b3d6614a95a2

import Definitions.hex_a4.hex_dc.Def_Formalism_SharpRestriction_GrowthBounds_SourceCleaning
import Definitions.hex_c2.hex_39.Def_Formalism_PolynomialDimension_DetMulEqSumAdjugate
import Definitions.hex_d6.hex_41.Def_Formalism_SubspaceCounting_ChoiceOfTopsRefined
import Definitions.hex_14.hex_35.Def_Formalism_GrowthSums_LemmaATwoFactList
import Definitions.hex_05.hex_84.Def_Formalism_PolynomialDimension_FinalNum
import Definitions.hex_ee.hex_26.Def_Formalism_SharpRestriction_GrowthBounds_WittFrameLocaliserOrders
import Theorems.hex_c1.hex_de.Thm_Formalism_MainNotions_G_WittFrameLocaliserOrders_divisibility_of_homogeneous_field_lemma
import Theorems.hex_6b.hex_b8.Thm_Formalism_MainNotions_G_WittFrameLocaliserOrders_valuation_fraction_field_extension

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.WittFrameLocaliserOrders
open Formalism.MainNotions.G Formalism.MainNotions.SourceCleaning
namespace Formalism.MainNotions.G.WittFrameLocaliserOrders
theorem _root_.solution (D : Formalism.BasicNotions.D7) (h : LargePrimeLengthVanishing D) : Conclusion5 D := divisibility_of_homogeneous_field_lemma D h valuation_fraction_field_extension
end Formalism.MainNotions.G.WittFrameLocaliserOrders
