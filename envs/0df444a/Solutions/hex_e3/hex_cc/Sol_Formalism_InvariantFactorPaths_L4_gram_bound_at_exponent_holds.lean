-- Prove2me | solution 1 for Formalism.InvariantFactorPaths.L4.gram_bound_at_exponent_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T08:30:59.750763+00:00
-- url     : https://prove2.me/submissions/16a0251e-8ab3-43b8-8eb7-d5ec8ed4f328

import Definitions.hex_58.hex_b2.Def_Formalism_ThetaLogCoordinates_FockResolutionOnto_StatementG
import Definitions.hex_9a.hex_58.Def_Formalism_ThetaLogCoordinates_FockResolutionOnto_StatementF
import Definitions.hex_40.hex_0d.Def_Formalism_ThetaLogCoordinates_FockResolutionOnto_MulEarlyModP
import Definitions.hex_17.hex_73.Def_Formalism_ThetaLogCoordinates_TraceIsometryWeights_DischargeHeightBound
import Definitions.hex_ee.hex_27.Def_Formalism_ThetaLogCoordinates_TraceIsometryWeights_FinalM
import Definitions.hex_1e.hex_03.Def_Formalism_ThetaLogCoordinates_FockResolutionOnto_FockMonomialProofs_GramBoundUnconditionalOfSat
import Theorems.hex_ee.hex_73.Thm_Formalism_InvariantFactorPaths_L4_hypPE_setLast
import Theorems.hex_16.hex_63.Thm_Formalism_InvariantFactorPaths_L4_kappa_numeric_holds
import Theorems.hex_e5.hex_eb.Thm_Formalism_InvariantFactorPaths_L4_gram_bound_mod_p_lifting_holds

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.InvariantFactorPaths Formalism.InvariantFactorPaths.L4
open Formalism.GM Formalism.GM.M Formalism.GM.TM Formalism.GM.MeanGammaLemmas Formalism.CountingSumsFrames Formalism.InvariantFactorPaths.PW MvPolynomial Finset
namespace Formalism.InvariantFactorPaths.L4
theorem _root_.solution : GramBoundAtExponent := by
  intro p _ K r _ LLw q J M ρ a κ hr hρ hv ht hκ hL
  exact gram_bound_mod_p_lifting_holds p K r LLw J M ρ (kapC p r LLw.total) κ hr hρ hv (hypPE_setLast LLw ρ) hL
    ((kappa_numeric_holds p K r a LLw.total hr ht).trans hκ)
end Formalism.InvariantFactorPaths.L4
