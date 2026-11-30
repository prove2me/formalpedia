-- Prove2me | solution 1 for MassDataLevelSSteps.haarIdxLoc_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T10:56:23.137634+00:00
-- url     : https://prove2.me/submissions/ca2ce6bc-fc33-43de-a95a-d66141a949fe

import Mathlib
import Definitions.hex_42.hex_ff.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LevelStructures_FinProjOpen
import Definitions.hex_40.hex_6f.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_StabilizerOrbitVolume_SdUniq
import Definitions.hex_21.hex_b6.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LevelStructures_EvalVOpen
import Theorems.hex_cf.hex_c8.Thm_MassDataLevelSSteps_evalVOpen_holds
import Theorems.hex_84.hex_00.Thm_MassDataLevelSSteps_finProjOpen_holds
import Theorems.hex_f3.hex_ce.Thm_MassDataLevelSSteps_haarIdxLoc_of_open


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MassDataLevelSSteps
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.SG.Measures NumberField IsDedekindDomain
open Formalism.MainNotions.S (AutInst)
open scoped TensorProduct
namespace MassDataLevelSSteps
theorem _root_.solution : HaarIdxLoc :=
  haarIdxLoc_of_open finProjOpen_holds evalVOpen_holds
end MassDataLevelSSteps
