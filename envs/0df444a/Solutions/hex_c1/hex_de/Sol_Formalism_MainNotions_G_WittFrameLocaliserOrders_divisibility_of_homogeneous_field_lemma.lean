-- Prove2me | solution 1 for Formalism.MainNotions.G.WittFrameLocaliserOrders.divisibility_of_homogeneous_field_lemma
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T21:32:29.900994+00:00
-- url     : https://prove2.me/submissions/ad077858-bad1-422e-a100-9a48e04ae6de

import Definitions.hex_a4.hex_dc.Def_Formalism_SharpRestriction_GrowthBounds_SourceCleaning
import Definitions.hex_c2.hex_39.Def_Formalism_PolynomialDimension_DetMulEqSumAdjugate
import Definitions.hex_d6.hex_41.Def_Formalism_SubspaceCounting_ChoiceOfTopsRefined
import Definitions.hex_14.hex_35.Def_Formalism_GrowthSums_LemmaATwoFactList
import Definitions.hex_05.hex_84.Def_Formalism_PolynomialDimension_FinalNum
import Definitions.hex_ee.hex_26.Def_Formalism_SharpRestriction_GrowthBounds_WittFrameLocaliserOrders
import Theorems.hex_f7.hex_69.Thm_Formalism_MainNotions_G_WittFrameLocaliserOrders_divisibility_of_field_lemma_and_facts
import Theorems.hex_31.hex_9e.Thm_Formalism_MainNotions_G_WittFrameLocaliserOrders_components_preserve_valuation
import Theorems.hex_12.hex_78.Thm_Formalism_MainNotions_G_WittFrameLocaliserOrders_gauss_quotient_integral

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
theorem _root_.solution (D : Formalism.BasicNotions.D7) (hE : FieldMultidegreeDivisibility) (hB : IntegralToFieldBaseChange) : Conclusion5 D :=
  divisibility_of_field_lemma_and_facts D hE hB components_preserve_valuation gauss_quotient_integral
end Formalism.MainNotions.G.WittFrameLocaliserOrders
