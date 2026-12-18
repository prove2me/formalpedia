-- Prove2me | solution 1 for PositivityTheory.CWB.casselmanWallach
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-17T22:34:45.427386+00:00
-- url     : https://prove2.me/submissions/100d7ce1-601c-4843-b63e-807ea08c5de0

import Definitions.hex_9b.hex_0a.Def_Development_WeilBound_CoreStatements_PublishedTheorems_CasselmanWallach_CwOf
import Definitions.hex_04.hex_a0.Def_Development_WeilBound_CoreStatements_PublishedTheorems_CasselmanWallach_EtaleCohomologyNegativeVanishingDegreeZero
import Definitions.hex_b4.hex_8c.Def_Development_WeilBound_CoreStatements_PublishedTheorems_CasselmanWallach_FinalB
import Theorems.hex_a1.hex_f1.Thm_PositivityTheory_CWB_maxPr
import Theorems.hex_da.hex_56.Thm_PositivityTheory_CW_cw_of


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PositivityTheory PositivityTheory.CWB
open PositivityTheory.CW
namespace PositivityTheory.CWB
theorem _root_.solution : GlobalTheory.Published.CasselmanWallach := cw_of maxPr
end PositivityTheory.CWB
