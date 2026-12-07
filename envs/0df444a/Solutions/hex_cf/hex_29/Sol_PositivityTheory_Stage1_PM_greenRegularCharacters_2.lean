-- Prove2me | solution 2 for PositivityTheory.Stage1.PM.greenRegularCharacters
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T20:33:56.781594+00:00
-- url     : https://prove2.me/submissions/9a05abfc-31c7-407c-b5bb-99feb9eb215f

import Definitions.hex_eb.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_GreenCuspidalCharsByRegularCharsProofStatement
import Definitions.hex_c7.hex_c1.Def_Development_WeilBound_CoreStatements_StandardPublishedResults_StandardTheoremStatements_GreenRegularCharacters
import Theorems.hex_db.hex_0f.Thm_GlobalTheory_T_greenCuspidalCharsByRegularChars_proof


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PositivityTheory PositivityTheory.Stage1 PositivityTheory.Stage1.PM
namespace PositivityTheory.Stage1.PM
theorem _root_.solution : GlobalTheory.Published.GreenRegularCharacters :=
  GlobalTheory.T.greenCuspidalCharsByRegularChars_proof
end PositivityTheory.Stage1.PM
