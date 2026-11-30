-- Prove2me | solution 1 for GlobalTheory.T.nablaOperatorFrameSeries_of_steps
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T19:04:01.100901+00:00
-- url     : https://prove2.me/submissions/3fdfab31-2f1e-4de4-acfc-309f220b3f4b

import Mathlib
import Definitions.hex_ff.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NablaOperatorFrameSeriesOfSteps
import Definitions.hex_18.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MvIsIntMapMap
import Definitions.hex_3c.hex_00.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NablaOperatorFrameSeriesOfStepsStatement
import Theorems.hex_bf.hex_96.Thm_GlobalTheory_IsoTriv_nabSt_of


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
theorem _root_.solution : InvDerSt → LinSt → FrameSt → NabSt := by
  first | exact @GlobalTheory.IsoTriv.nabSt_of | exact GlobalTheory.IsoTriv.nabSt_of | (intros; apply GlobalTheory.IsoTriv.nabSt_of <;> assumption)
end _root_.GlobalTheory.T
