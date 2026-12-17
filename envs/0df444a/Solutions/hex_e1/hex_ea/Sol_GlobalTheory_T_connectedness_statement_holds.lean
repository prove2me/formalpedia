-- Prove2me | solution 1 for GlobalTheory.T.connectedness_statement_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T04:54:14.628083+00:00
-- url     : https://prove2.me/submissions/33ed12e6-31c5-4c3a-92b7-ce9647c92ff4

import Mathlib
import Definitions.hex_15.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConnectednessStatementHolds
import Mathlib
import Definitions.hex_ae.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MapPairDetCovec
import Definitions.hex_2b.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConnectednessStatementHoldsStatement
import Theorems.hex_bb.hex_b7.Thm_GlobalTheory_FlatModel_connected_of_hypotheses


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.FlatModel
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : GlobalTheory.CovTop.Hypotheses2 → ConnSt := by
  first | exact @GlobalTheory.FlatModel.connected_of_hypotheses | exact GlobalTheory.FlatModel.connected_of_hypotheses | (intros; apply GlobalTheory.FlatModel.connected_of_hypotheses <;> assumption)
end _root_.GlobalTheory.T
