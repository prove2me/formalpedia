-- Prove2me | solution 1 for GlobalTheory.T.eisenstein_basic_first
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T20:09:46.311056+00:00
-- url     : https://prove2.me/submissions/7e106bc2-abb3-400d-b002-d33adcf83707

import Mathlib
import Definitions.hex_95.hex_0f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_EisensteinBasicFirst
import Definitions.hex_f8.hex_e7.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_VerticalStrips_UnramifiedEulerProductIntegral
import Definitions.hex_f2.hex_74.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_EisensteinBasicFirstStatement
import Theorems.hex_02.hex_05.Thm_GlobalTheory_CompanionTheory_RSEuler_eulerProduct_integral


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
theorem _root_.solution : Ad3.R.B0 → Ad3.R.E1 := by
  first | exact @GlobalTheory.CompanionTheory.RSEuler.eulerProduct_integral | exact GlobalTheory.CompanionTheory.RSEuler.eulerProduct_integral | (intros; apply GlobalTheory.CompanionTheory.RSEuler.eulerProduct_integral <;> assumption)
end _root_.GlobalTheory.T
