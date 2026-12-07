-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Parseval.Ibp.continuous_phase
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T14:14:15.4657+00:00
-- url     : https://prove2.me/submissions/56350c69-af38-46ca-8e62-d860699df10e

import Mathlib
import Definitions.hex_f7.hex_2f.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_RealLocalIntegrals_RealGammaLimits_UnipotentTateFunctionalEquation
import Definitions.hex_d3.hex_48.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_RealLocalIntegrals_RealGammaLimits_FunctionalEquationGL2GL1Complex
import Definitions.hex_0c.hex_d5.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_GauIntegrable
import Definitions.hex_b8.hex_0e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IntegrableCatPhase

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Parseval GlobalTheory.CompanionTheory.Parseval.Ibp
open Ad3 Ad3.LR
namespace GlobalTheory.CompanionTheory.Parseval.Ibp
theorem _root_.solution (ξ : Fin 2 → ℝ) : Continuous (phase ξ) := by
  unfold phase
  fun_prop
end GlobalTheory.CompanionTheory.Parseval.Ibp
