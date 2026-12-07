-- Prove2me | solution 1 for GlobalTheory.T.newform_multiplicity_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T21:18:48.987904+00:00
-- url     : https://prove2.me/submissions/3542409c-bc97-477f-8658-b82960f71a40

import Mathlib
import Definitions.hex_0c.hex_88.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_NewformMultiplicityOne
import Definitions.hex_f8.hex_e7.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_VerticalStrips_UnramifiedEulerProductIntegral
import Definitions.hex_85.hex_fc.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_NewformMultiplicityOneStatement
import Theorems.hex_d9.hex_bc.Thm_GlobalTheory_CompanionTheory_RankinTestVector_main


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
theorem _root_.solution : Ad3.R.A2 → Ad3.R.C1 → Ad3.R.M1 := by
  first | exact @GlobalTheory.CompanionTheory.RankinTestVector.main | exact GlobalTheory.CompanionTheory.RankinTestVector.main | (intros; apply GlobalTheory.CompanionTheory.RankinTestVector.main <;> assumption)
end _root_.GlobalTheory.T
