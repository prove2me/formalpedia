-- Prove2me | solution 1 for GlobalTheory.T.newform_hecke_eigenvalue
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-18T07:09:16.315163+00:00
-- url     : https://prove2.me/submissions/74f34331-b55f-4757-875e-bec3d162760b

import Mathlib
import Definitions.hex_bb.hex_89.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_NewformHeckeEigenvalue
import Definitions.hex_f8.hex_e7.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_VerticalStrips_UnramifiedEulerProductIntegral
import Definitions.hex_04.hex_eb.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_NewformHeckeEigenvalueStatement
import Theorems.hex_7c.hex_10.Thm_GlobalTheory_CompanionTheory_WhitU_eq_zero_of_eigen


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
theorem _root_.solution : Ad3.R.C1 → Ad3.R.U1 := by
  first | exact @GlobalTheory.CompanionTheory.WhitU.eq_zero_of_eigen | exact GlobalTheory.CompanionTheory.WhitU.eq_zero_of_eigen | (intros; apply GlobalTheory.CompanionTheory.WhitU.eq_zero_of_eigen <;> assumption)
end _root_.GlobalTheory.T
