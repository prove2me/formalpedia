-- Prove2me | solution 1 for GlobalTheory.T.rankin_selberg_functional_equation
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T14:12:38.966509+00:00
-- url     : https://prove2.me/submissions/d068d6e1-4306-488b-9753-c179e99c4612

import Mathlib
import Definitions.hex_02.hex_93.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RankinSelbergFunctionalEquation
import Definitions.hex_f8.hex_e7.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_VerticalStrips_UnramifiedEulerProductIntegral
import Definitions.hex_a7.hex_a3.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RankinSelbergFunctionalEquationStatement
import Theorems.hex_19.hex_c3.Thm_GlobalTheory_CompanionTheory_RankinSelberg_a9_of_a0_a1_eigenbasis_a6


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
theorem _root_.solution : Ad3.R.A1 → Ad3.R.A6 → Ad3.R.A8 → Ad3.R.LocalGammaFunctionalEquation → Ad3.R.A9 := by
  first | exact @GlobalTheory.CompanionTheory.RankinSelberg.a9_of_a0_a1_eigenbasis_a6 | exact GlobalTheory.CompanionTheory.RankinSelberg.a9_of_a0_a1_eigenbasis_a6 | (intros; apply GlobalTheory.CompanionTheory.RankinSelberg.a9_of_a0_a1_eigenbasis_a6 <;> assumption)
end _root_.GlobalTheory.T
