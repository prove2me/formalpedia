-- Prove2me | solution 1 for GlobalTheory.T.log_abs_basic_facts
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T17:31:36.082132+00:00
-- url     : https://prove2.me/submissions/87f2eba6-d216-409d-b232-7168222c5cab

import Mathlib
import Definitions.hex_33.hex_4a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LogAbsBasicFacts
import Definitions.hex_e5.hex_f3.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_IsotropicMahlerBounds_LogAbsoluteWedges_LogAbsBasic
import Definitions.hex_9c.hex_a9.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LogAbsBasicFactsStatement
import Theorems.hex_6a.hex_97.Thm_GlobalTheory_CompanionTheory_LogAbs_logAbsBasic


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix PositivityTheory.Rg.BcB PositivityTheory.Rg.BcB.D1
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : LogAbsBasic := by
  first | exact @GlobalTheory.CompanionTheory.LogAbs.logAbsBasic | exact GlobalTheory.CompanionTheory.LogAbs.logAbsBasic | (intros; apply GlobalTheory.CompanionTheory.LogAbs.logAbsBasic <;> assumption)
end _root_.GlobalTheory.T
