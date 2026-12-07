-- Prove2me | solution 1 for GlobalTheory.T.eisenstein_basic_third
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T18:12:06.90811+00:00
-- url     : https://prove2.me/submissions/16a1163c-030c-42ad-9cb2-ff5e75aa3ed1

import Mathlib
import Definitions.hex_09.hex_0c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_EisensteinBasicThird
import Definitions.hex_f8.hex_e7.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_VerticalStrips_UnramifiedEulerProductIntegral
import Definitions.hex_8a.hex_8d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_EisensteinBasicThirdStatement
import Theorems.hex_06.hex_79.Thm_GlobalTheory_CompanionTheory_RSCompact_integral_prod_finAt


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
theorem _root_.solution : Ad3.R.B0 → Ad3.R.E3 := by
  first | exact @GlobalTheory.CompanionTheory.RSCompact.integral_prod_finAt | exact GlobalTheory.CompanionTheory.RSCompact.integral_prod_finAt | (intros; apply GlobalTheory.CompanionTheory.RSCompact.integral_prod_finAt <;> assumption)
end _root_.GlobalTheory.T
