-- Prove2me | solution 1 for GlobalTheory.T.basic_character_unramified
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T12:34:55.024427+00:00
-- url     : https://prove2.me/submissions/2faa7d0f-e010-484f-b28c-1160ec6d1ec5

import Mathlib
import Definitions.hex_fe.hex_d9.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_BasicCharacterLocalComponent
import Definitions.hex_c6.hex_1c.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_UnramifiedWhittaker_BasisSet
import Definitions.hex_84.hex_ba.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_BasicCharacterLocalComponentStatement
import Theorems.hex_81.hex_7c.Thm_GlobalTheory_CompanionTheory_AdelicCharLocal_psiBasic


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
theorem _root_.solution : PositivityTheory.SiegelWeilFormula.Gunr.PsiBasic := by
  first | exact @GlobalTheory.CompanionTheory.AdelicCharLocal.psiBasic | exact GlobalTheory.CompanionTheory.AdelicCharLocal.psiBasic | (intros; apply GlobalTheory.CompanionTheory.AdelicCharLocal.psiBasic <;> assumption)
end _root_.GlobalTheory.T
