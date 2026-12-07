-- Prove2me | solution 2 for GlobalTheory.T.nonzeroFlagProbabilityBound_of_volumeRatioInduction
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-07T02:38:19.407486+00:00
-- url     : https://prove2.me/submissions/f74250e0-98f6-4cac-b6c7-95751dd12c54

import Mathlib
import Definitions.hex_57.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_NonzeroFlagProbabilityBoundOfVolumeRatioInductio
import Definitions.hex_ac.hex_e1.Def_Development_AbelianVarietyTheory_Statements_CuspFrameWeights_SameKindIsometric
import Definitions.hex_75.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_NonzeroFlagProbabilityBoundOfVolumeRatioInductioStatement
import Theorems.hex_74.hex_63.Thm_GlobalTheory_NonzeroFlag_nonzeroFlagBound


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField Matrix Finset Formalism.MainNotions.S GlobalTheory.Count GlobalTheory.FlagMeas
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : VolumeStep → NonzeroFlagBound := by
  first | exact @GlobalTheory.NonzeroFlag.nonzeroFlagBound | exact GlobalTheory.NonzeroFlag.nonzeroFlagBound | (intros; apply GlobalTheory.NonzeroFlag.nonzeroFlagBound <;> assumption)
end _root_.GlobalTheory.T
