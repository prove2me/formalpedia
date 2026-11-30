-- Prove2me | solution 1 for GlobalTheory.T.limitActionIntegralPoint_of_steps
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T18:30:35.207134+00:00
-- url     : https://prove2.me/submissions/3a7331b4-82ef-4f82-b2cc-f95ae540f4c7

import Mathlib
import Definitions.hex_d0.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LimitActionIntegralPointOfSteps
import Definitions.hex_18.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MvIsIntMapMap
import Definitions.hex_28.hex_da.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LimitActionIntegralPointOfStepsStatement
import Theorems.hex_e3.hex_14.Thm_GlobalTheory_IsoTriv_limPt_of_steps


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.IsoTriv
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : AddSt → ActSt → ContSt → LimPtSt := by
  first | exact @GlobalTheory.IsoTriv.limPt_of_steps | exact GlobalTheory.IsoTriv.limPt_of_steps | (intros; apply GlobalTheory.IsoTriv.limPt_of_steps <;> assumption)
end _root_.GlobalTheory.T
