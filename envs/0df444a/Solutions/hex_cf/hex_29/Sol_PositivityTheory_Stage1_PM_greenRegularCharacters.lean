-- Prove2me | solution 1 for PositivityTheory.Stage1.PM.greenRegularCharacters
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-06T06:59:41.294863+00:00
-- url     : https://prove2.me/submissions/d3ba456d-1aaf-4ef5-a201-2dac312843f4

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
theorem solution : GlobalTheory.Published.GreenRegularCharacters := by
  exact GlobalTheory.T.greenCuspidalCharsByRegularChars_proof
