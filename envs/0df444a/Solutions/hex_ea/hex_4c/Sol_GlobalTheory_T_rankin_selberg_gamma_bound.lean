-- Prove2me | solution 1 for GlobalTheory.T.rankin_selberg_gamma_bound
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T20:49:36.162273+00:00
-- url     : https://prove2.me/submissions/e8e5d8b5-28d4-4b54-85c3-9c037e881c53

import Mathlib
import Definitions.hex_60.hex_7c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RankinSelbergGammaBound
import Definitions.hex_f8.hex_e7.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_VerticalStrips_UnramifiedEulerProductIntegral
import Definitions.hex_9b.hex_21.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RankinSelbergGammaBoundStatement
import Theorems.hex_ce.hex_ab.Thm_GlobalTheory_CompanionTheory_RankinSelberg_RealGamma_main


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
theorem _root_.solution : Ad3.R.RealPlaceGammaFactors := by
  first | exact @GlobalTheory.CompanionTheory.RankinSelberg.RealGamma.main | exact GlobalTheory.CompanionTheory.RankinSelberg.RealGamma.main | (intros; apply GlobalTheory.CompanionTheory.RankinSelberg.RealGamma.main <;> assumption)
end _root_.GlobalTheory.T
