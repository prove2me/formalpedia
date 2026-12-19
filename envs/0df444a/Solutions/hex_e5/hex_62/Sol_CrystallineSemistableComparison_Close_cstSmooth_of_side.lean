-- Prove2me | solution 1 for CrystallineSemistableComparison.Close.cstSmooth_of_side
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-19T14:48:37.458588+00:00
-- url     : https://prove2.me/submissions/b722ebf8-eb5e-40c8-a4e4-a253160cb072

import Definitions.hex_e0.hex_67.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_BocksteinBaseChange_OutBridge
import Definitions.hex_ba.hex_56.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_BocksteinBaseChange_CstSmoothOfSide
import Theorems.hex_f2.hex_dc.Thm_CrystallineSemistableComparison_Out_cstSmooth_of_side
import Theorems.hex_31.hex_21.Thm_CrystallineSemistableComparison_cstSmooth_of_side


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CrystallineSemistableComparison CrystallineSemistableComparison.Close
namespace CrystallineSemistableComparison.Close
theorem _root_.solution (h : CrystallineSemistableComparison.Out.EtSideS) : CrystallineSemistableComparison.Out.CstSmooth := CrystallineSemistableComparison.Out.cstSmooth_of_side h
end CrystallineSemistableComparison.Close
