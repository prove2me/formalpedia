-- Prove2me | solution 1 for GlobalTheory.T.global_functional_equation_h1
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T20:42:32.714245+00:00
-- url     : https://prove2.me/submissions/6584ba1d-d9d3-4044-9d27-2501f0128394

import Mathlib
import Definitions.hex_3f.hex_fd.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_GlobalFunctionalEquationH1
import Definitions.hex_f8.hex_e7.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_VerticalStrips_UnramifiedEulerProductIntegral
import Definitions.hex_06.hex_ae.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_GlobalFunctionalEquationH1Statement
import Theorems.hex_5c.hex_01.Thm_GlobalTheory_CompanionTheory_HeckePartial_partial_functional_equation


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
theorem _root_.solution : Ad3.R.B0 → Ad3.R.E2 → Ad3.R.H1 := by
  first | exact @GlobalTheory.CompanionTheory.HeckePartial.partial_functional_equation | exact GlobalTheory.CompanionTheory.HeckePartial.partial_functional_equation | (intros; apply GlobalTheory.CompanionTheory.HeckePartial.partial_functional_equation <;> assumption)
end _root_.GlobalTheory.T
