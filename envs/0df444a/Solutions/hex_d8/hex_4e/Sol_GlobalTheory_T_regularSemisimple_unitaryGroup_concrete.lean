-- Prove2me | solution 1 for GlobalTheory.T.regularSemisimple_unitaryGroup_concrete
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T17:31:31.729394+00:00
-- url     : https://prove2.me/submissions/bb0bf564-10bd-4e1b-a30d-17d5b5ac414f

import Mathlib
import Definitions.hex_52.hex_21.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_RegularSemisimpleUnitaryGroupConcrete
import Definitions.hex_c5.hex_69.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_CentralizerTensorForms
import Definitions.hex_23.hex_24.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_RegularSemisimpleUnitaryGroupConcreteStatement
import Theorems.hex_a6.hex_c4.Thm_GlobalTheory_RegSSObj_regularSemisimple
import Theorems.hex_17.hex_75.Thm_GlobalTheory_RegSS_regularSemisimple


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
theorem _root_.solution : GlobalTheory.IndefiniteRowSideFullHecke.CentralizerTensorForms.RegularSemisimple := by
  first | exact @GlobalTheory.RegSSObj.regularSemisimple | exact GlobalTheory.RegSSObj.regularSemisimple | (intros; apply GlobalTheory.RegSSObj.regularSemisimple <;> assumption)
end _root_.GlobalTheory.T
