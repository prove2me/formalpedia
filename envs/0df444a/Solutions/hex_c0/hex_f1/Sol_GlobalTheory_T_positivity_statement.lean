-- Prove2me | solution 1 for GlobalTheory.T.positivity_statement
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T17:26:46.836199+00:00
-- url     : https://prove2.me/submissions/84c4536b-bcc2-4cd3-a1bb-f3114fe6bb83

import Mathlib
import Definitions.hex_bd.hex_59.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PositivityStatement
import Definitions.hex_db.hex_90.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_JpUnif
import Definitions.hex_d3.hex_bb.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PositivityStatementStatement
import Theorems.hex_2e.hex_d2.Thm_GlobalTheory_CompanionTheory_Jp_Pos_jpPos


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.CompanionTheory.Jp
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : GlobalTheory.CompanionTheory.Jp.JpPos := by
  first | exact @GlobalTheory.CompanionTheory.Jp.Pos.jpPos | exact GlobalTheory.CompanionTheory.Jp.Pos.jpPos | (intros; apply GlobalTheory.CompanionTheory.Jp.Pos.jpPos <;> assumption)
end _root_.GlobalTheory.T
