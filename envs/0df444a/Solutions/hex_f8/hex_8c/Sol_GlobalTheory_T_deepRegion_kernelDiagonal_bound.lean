-- Prove2me | solution 1 for GlobalTheory.T.deepRegion_kernelDiagonal_bound
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-04T01:59:56.635958+00:00
-- url     : https://prove2.me/submissions/a2c6a568-7b9c-4a02-88c8-0c674f92de83

import Mathlib
import Definitions.hex_16.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_DeepRegionKernelDiagonalBound
import Definitions.hex_ba.hex_eb.Def_Development_AbelianVarietyTheory_Statements_CuspFrameWeights_ConvolutionSmoothL2
import Definitions.hex_ac.hex_e1.Def_Development_AbelianVarietyTheory_Statements_CuspFrameWeights_SameKindIsometric
import Definitions.hex_3b.hex_f7.Def_Development_AbelianVarietyTheory_BlockTheory_SiegelWeilLocal_DeepKernelBound
import Definitions.hex_9f.hex_af.Def_Development_AbelianVarietyTheory_BlockTheory_SiegelWeilLocal_DeepSetBound
import Definitions.hex_6b.hex_62.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_DeepRegionKernelDiagonalBoundStatement
import Theorems.hex_fe.hex_61.Thm_GlobalTheory_DeepRegion_deepBound
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField Matrix Finset Formalism.MainNotions.S Formalism.REAL Formalism.QuantumDeterminants GlobalTheory.Count GlobalTheory.Dec
open scoped InnerProductSpace ContDiff
set_option maxHeartbeats 1000000
theorem solution : GlobalTheory.FlagMeas.AbsoluteVolume → GlobalTheory.IndefiniteRowSideFullHecke.DeepKernelRadiusBound.DeepKernelBound → GlobalTheory.IndefiniteRowSideFullHecke.DeepSet.DeepBound := by
  first | exact @GlobalTheory.DeepRegion.deepBound | (intros; apply GlobalTheory.DeepRegion.deepBound <;> all_goals assumption)
