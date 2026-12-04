-- Prove2me | solution 1 for Formalism.L2.SG.Pf.rowMainEqC_of_steps2
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T22:27:39.577485+00:00
-- url     : https://prove2.me/submissions/e0f9ca49-bebc-480a-a378-0b21bd27c5c9

import Mathlib
import Definitions.hex_6b.hex_24.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_MainEqCut
import Definitions.hex_e1.hex_93.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_StepHeightOfNormOne
import Definitions.hex_03.hex_9b.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_MainEqSteps
import Theorems.hex_f5.hex_fa.Thm_Formalism_L2_SG_Pf_MainEqSteps_stepHeightG_of_normOne
import Theorems.hex_18.hex_01.Thm_Formalism_L2_SG_Pf_genCutC_of_steps
import Theorems.hex_e0.hex_f8.Thm_Formalism_L2_SG_NGCut_sizes_of_hypotheses
import Theorems.hex_c3.hex_35.Thm_Formalism_L2_SG_Pf_MainEqCut_meanAmplitudeGeneric_holds
import Theorems.hex_e9.hex_96.Thm_Formalism_L2_SG_Pf_rowMainEqC_of_cut


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical
open MeasureTheory NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.L2.SG.HidaSetting Formalism.L2.SG.PoincareInHH.PoincareSetting
  Formalism.L2.SG.TermOp Formalism.L2.SG.Full Formalism.FourierDecayAlt Formalism.L2.SG.RowsConc Formalism.L2.SG.NGData Formalism.L2.SG.Pf.MainEqCut
set_option linter.dupNamespace false
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf
open Formalism.L2.SG.Pf.MainEqSteps
namespace Formalism.L2.SG.Pf
theorem _root_.solution (hCh : PN.NGChain) (hC : StepClassG) (hN : StepNormalsG) (hP : StepPointsG)
    (hO : StepNormOneG) (hA : StepAnalyticG) : RowMainEqC :=
  rowMainEqC_of_cut hCh Formalism.L2.SG.Pf.MainEqCut.meanAmplitudeGeneric_holds
    (genCutC_of_steps Formalism.L2.SG.NGCut.sizes_of_hypotheses hC hN hP (stepHeightG_of_normOne hO) hA)
end Formalism.L2.SG.Pf
