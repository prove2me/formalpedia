-- Prove2me | solution 1 for GlobalTheory.T.norm_commutes_separable_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T01:37:52.783444+00:00
-- url     : https://prove2.me/submissions/d00ea583-015b-44ff-bdda-8f2c1b1364e2

import Mathlib
import Definitions.hex_da.hex_90.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_NormCommutesSeparableHolds
import Definitions.hex_ca.hex_05.Def_Development_WeilBound_RepresentationTheoryGL_TwistedFactors_IntegralUnitBaseChange_Development
import Definitions.hex_fe.hex_2e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_NormCommutesSeparableHoldsStatement
import Theorems.hex_f2.hex_ab.Thm_GlobalTheory_CompanionTheory_TfLoc_norm_commutes_of_separable


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : PositivityTheory.Rg.Tf.Loc.A1 → PositivityTheory.Rg.Tf.Loc.A2 := by
  first | exact @GlobalTheory.CompanionTheory.TfLoc.norm_commutes_of_separable | exact GlobalTheory.CompanionTheory.TfLoc.norm_commutes_of_separable | (intros; apply GlobalTheory.CompanionTheory.TfLoc.norm_commutes_of_separable <;> assumption)
end _root_.GlobalTheory.T
