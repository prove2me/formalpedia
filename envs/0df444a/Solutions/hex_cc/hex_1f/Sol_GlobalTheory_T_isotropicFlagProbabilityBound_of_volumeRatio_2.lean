-- Prove2me | solution 2 for GlobalTheory.T.isotropicFlagProbabilityBound_of_volumeRatio
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-07T01:49:19.741477+00:00
-- url     : https://prove2.me/submissions/86481b07-04ce-41f4-a3b7-37f78400e554

import Mathlib
import Definitions.hex_e5.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IsotropicFlagProbabilityBoundOfVolumeRatio
import Definitions.hex_ac.hex_e1.Def_Development_AbelianVarietyTheory_Statements_CuspFrameWeights_SameKindIsometric
import Definitions.hex_ab.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IsotropicFlagProbabilityBoundOfVolumeRatioStatement
import Theorems.hex_13.hex_5d.Thm_GlobalTheory_FlagMeas_Bound_flagMeasureBound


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
theorem _root_.solution : VolumeStep → FlagMeasureBound := by
  first | exact @GlobalTheory.FlagMeas.Bound.flagMeasureBound | exact GlobalTheory.FlagMeas.Bound.flagMeasureBound | (intros; apply GlobalTheory.FlagMeas.Bound.flagMeasureBound <;> assumption)
end _root_.GlobalTheory.T
