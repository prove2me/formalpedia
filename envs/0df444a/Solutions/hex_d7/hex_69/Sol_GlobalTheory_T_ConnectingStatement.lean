-- Prove2me | solution 1 for GlobalTheory.T.ConnectingStatement
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-18T02:50:49.941623+00:00
-- url     : https://prove2.me/submissions/56ed7d42-aac4-401c-a275-7533475d9c29

import Mathlib
import Definitions.hex_a9.hex_97.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConnectingStatement
import Definitions.hex_fb.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InducesPl
import Definitions.hex_31.hex_11.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConnectingStatementStatement
import Theorems.hex_df.hex_c6.Thm_GlobalTheory_DetHT_Bridge_bridge


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.DetHT
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : BridgeSt := by
  first | exact @GlobalTheory.DetHT.Bridge.bridge | exact GlobalTheory.DetHT.Bridge.bridge | (intros; apply GlobalTheory.DetHT.Bridge.bridge <;> assumption)
end _root_.GlobalTheory.T
