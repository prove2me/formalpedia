-- Prove2me | solution 1 for Formalism.SLP.GlobalBoundRefinements.Final.formCoeff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-25T17:36:03.365551+00:00
-- url     : https://prove2.me/submissions/bc003551-02ec-4c43-82d2-8dc8231c6105

import Definitions.hex_8b.hex_37.Def_Formalism_HyperbolicPlaceProducts_DetIndexProductHyperbolicInequality
import Definitions.hex_3c.hex_af.Def_Formalism_HyperbolicPlaceProducts_SubgroupIndexCounts_DetIndexProductHyperbolicInequality
import Definitions.hex_30.hex_bf.Def_Formalism_HyperbolicPlaceProducts_SubgroupIndexCounts_ArithmeticLatticeHypothesis
import Definitions.hex_c8.hex_91.Def_Formalism_HyperbolicPlaceProducts_SubgroupIndexCounts_ProdInfinitePlaceLeOfIntegral
import Definitions.hex_66.hex_08.Def_Formalism_HyperbolicPlaceProducts_SubgroupIndexCounts_TheoremBEntryFormula
import Definitions.hex_c2.hex_f7.Def_Formalism_HyperbolicPlaceProducts_ArithmeticCountRevised
import Theorems.hex_24.hex_ea.Thm_Formalism_SLP_GlobalBoundRefinements_P_coefficients_of_form_preserving


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.SLP Formalism.SLP.GlobalBoundRefinements Formalism.SLP.GlobalBoundRefinements.Final
namespace Formalism.SLP.GlobalBoundRefinements.Final
theorem _root_.solution : Formalism.SLP.GlobalBoundRefinements.FormCoeff := Formalism.SLP.GlobalBoundRefinements.P.coefficients_of_form_preserving
end Formalism.SLP.GlobalBoundRefinements.Final
