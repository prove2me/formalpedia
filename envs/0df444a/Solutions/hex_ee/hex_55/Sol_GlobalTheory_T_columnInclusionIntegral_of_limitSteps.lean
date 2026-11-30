-- Prove2me | solution 1 for GlobalTheory.T.columnInclusionIntegral_of_limitSteps
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T18:50:06.474619+00:00
-- url     : https://prove2.me/submissions/77317504-dded-40ab-9921-83dd94fbba3d

import Mathlib
import Definitions.hex_ab.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ColumnInclusionIntegralOfLimitSteps
import Definitions.hex_18.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MvIsIntMapMap
import Definitions.hex_6f.hex_37.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ColumnInclusionIntegralOfLimitStepsStatement
import Theorems.hex_de.hex_d0.Thm_GlobalTheory_IsoTriv_Incl_inclSt_of_lim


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
theorem _root_.solution : LimActSt → LimPtSt → LimFrameSt → InclSt := by
  first | exact @GlobalTheory.IsoTriv.Incl.inclSt_of_lim | exact GlobalTheory.IsoTriv.Incl.inclSt_of_lim | (intros; apply GlobalTheory.IsoTriv.Incl.inclSt_of_lim <;> assumption)
end _root_.GlobalTheory.T
