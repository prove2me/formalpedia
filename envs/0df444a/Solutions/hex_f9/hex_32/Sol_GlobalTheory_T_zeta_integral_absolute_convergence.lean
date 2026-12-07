-- Prove2me | solution 1 for GlobalTheory.T.zeta_integral_absolute_convergence
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T20:07:44.641479+00:00
-- url     : https://prove2.me/submissions/0d301f9e-eaec-4156-b8fc-7d568feada6e

import Mathlib
import Definitions.hex_b0.hex_0a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ZetaIntegralAbsoluteConvergence
import Definitions.hex_f8.hex_e7.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_VerticalStrips_UnramifiedEulerProductIntegral
import Definitions.hex_6f.hex_28.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ZetaIntegralAbsoluteConvergenceStatement
import Theorems.hex_f1.hex_1f.Thm_GlobalTheory_CompanionTheory_RankinSelberg_theta_functional_equation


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
theorem _root_.solution : Ad3.R.AdelicThetaPoissonSummation := by
  first | exact @GlobalTheory.CompanionTheory.RankinSelberg.theta_functional_equation | exact GlobalTheory.CompanionTheory.RankinSelberg.theta_functional_equation | (intros; apply GlobalTheory.CompanionTheory.RankinSelberg.theta_functional_equation <;> assumption)
end _root_.GlobalTheory.T
