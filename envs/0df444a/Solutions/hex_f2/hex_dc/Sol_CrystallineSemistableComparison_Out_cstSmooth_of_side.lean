-- Prove2me | solution 1 for CrystallineSemistableComparison.Out.cstSmooth_of_side
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-19T14:45:32.585722+00:00
-- url     : https://prove2.me/submissions/d206b456-4eb1-4ecd-9464-0585448830a3

import Definitions.hex_55.hex_b9.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CstSmooth
import Definitions.hex_0b.hex_b2.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_BocksteinBaseChange_CstSmooth2
import Definitions.hex_e0.hex_67.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_BocksteinBaseChange_OutBridge
import Theorems.hex_31.hex_21.Thm_CrystallineSemistableComparison_cstSmooth_of_side


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CrystallineSemistableComparison CrystallineSemistableComparison.Out
namespace CrystallineSemistableComparison.Out
theorem _root_.solution (h : EtSideS) : CstSmooth := CrystallineSemistableComparison.cstSmooth_of_side h
end CrystallineSemistableComparison.Out
