-- Prove2me | solution 1 for GlobalTheory.T.rowAnalyticFacts_of_four_steps
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T06:40:30.84354+00:00
-- url     : https://prove2.me/submissions/cc8f9645-7c66-4bdd-a96a-a6d28d07f709

import Mathlib
import Definitions.hex_95.hex_52.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_RowAnalyticFactsOfFourSteps
import Definitions.hex_39.hex_f1.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_FamDefs
import Definitions.hex_dd.hex_d4.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_NGVanish
import Definitions.hex_bb.hex_83.Def_Development_AbelianVarietyTheory_Statements_CuspFrameWeights_StepAnalyticConstantsP
import Definitions.hex_55.hex_99.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_RowAnalyticFactsOfFourStepsStatement
import Theorems.hex_54.hex_8a.Thm_GlobalTheory_NGRow_stepAnalyticP_of_steps
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.L2.SG.NGCut Formalism.L2.SG.NGAnalytic GlobalTheory.NGRow
set_option maxHeartbeats 1000000
theorem solution : StepPinExists → StepVanishPinned → StepLocGenPinnedC → StepThmBPinnedP → StepAnalyticP := by
  first | exact @GlobalTheory.NGRow.stepAnalyticP_of_steps | exact GlobalTheory.NGRow.stepAnalyticP_of_steps | (intros; apply GlobalTheory.NGRow.stepAnalyticP_of_steps <;> assumption)
