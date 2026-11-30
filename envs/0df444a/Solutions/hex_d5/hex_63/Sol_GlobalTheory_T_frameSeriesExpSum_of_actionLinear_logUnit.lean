-- Prove2me | solution 1 for GlobalTheory.T.frameSeriesExpSum_of_actionLinear_logUnit
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T18:51:01.344848+00:00
-- url     : https://prove2.me/submissions/9e455f82-87c9-4a0f-836e-a5e5ad0af378

import Mathlib
import Definitions.hex_9e.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FrameSeriesExpSumOfActionLinearLogUnit
import Definitions.hex_18.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MvIsIntMapMap
import Definitions.hex_fa.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FrameSeriesExpSumOfActionLinearLogUnitStatement
import Theorems.hex_fd.hex_55.Thm_GlobalTheory_IsoTriv_frameSt_of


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
theorem _root_.solution : ActSt → UnitSt → FrameSt := by
  first | exact @GlobalTheory.IsoTriv.frameSt_of | exact GlobalTheory.IsoTriv.frameSt_of | (intros; apply GlobalTheory.IsoTriv.frameSt_of <;> assumption)
end _root_.GlobalTheory.T
