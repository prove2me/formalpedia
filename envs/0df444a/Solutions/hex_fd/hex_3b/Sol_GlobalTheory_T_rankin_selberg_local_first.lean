-- Prove2me | solution 1 for GlobalTheory.T.rankin_selberg_local_first
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T16:18:58.93049+00:00
-- url     : https://prove2.me/submissions/22c0bdd8-df55-495b-a665-81b3714e2a80

import Mathlib
import Definitions.hex_79.hex_56.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RankinSelbergLocalFirst
import Definitions.hex_f8.hex_e7.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_VerticalStrips_UnramifiedEulerProductIntegral
import Definitions.hex_e0.hex_19.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RankinSelbergLocalFirstStatement
import Theorems.hex_1b.hex_2e.Thm_GlobalTheory_CompanionTheory_RankinSelbergRotation_a1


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
theorem _root_.solution : Ad3.R.A1 := by
  first | exact @GlobalTheory.CompanionTheory.RankinSelbergRotation.a1 | exact GlobalTheory.CompanionTheory.RankinSelbergRotation.a1 | (intros; apply GlobalTheory.CompanionTheory.RankinSelbergRotation.a1 <;> assumption)
end _root_.GlobalTheory.T
