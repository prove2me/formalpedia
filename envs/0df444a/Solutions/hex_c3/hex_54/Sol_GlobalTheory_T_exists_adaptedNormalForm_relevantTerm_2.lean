-- Prove2me | solution 2 for GlobalTheory.T.exists_adaptedNormalForm_relevantTerm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T19:51:05.072696+00:00
-- url     : https://prove2.me/submissions/95dbc2f5-4520-46c8-ad05-b5107e9fcdf4

import Mathlib
import Definitions.hex_96.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsAdaptedNormalFormRelevantTermProof
import Mathlib
import Definitions.hex_8e.hex_98.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_PerRowC
import Definitions.hex_23.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsAdaptedNormalFormRelevantTermProofStatement
import Theorems.hex_04.hex_5a.Thm_GlobalTheory_TypeAsm_nfExC_holds


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : GlobalTheory.TypeAsm.NFExC := by
  first | exact @GlobalTheory.TypeAsm.nfExC_holds | exact GlobalTheory.TypeAsm.nfExC_holds | (intros; apply GlobalTheory.TypeAsm.nfExC_holds <;> assumption)
end _root_.GlobalTheory.T
