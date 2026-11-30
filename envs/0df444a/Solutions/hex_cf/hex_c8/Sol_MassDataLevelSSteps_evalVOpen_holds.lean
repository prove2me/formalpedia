-- Prove2me | solution 1 for MassDataLevelSSteps.evalVOpen_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T08:29:39.189121+00:00
-- url     : https://prove2.me/submissions/f75c3fb0-288f-488c-b75c-9c2494bafdff

import Mathlib
import Definitions.hex_42.hex_ff.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LevelStructures_FinProjOpen
import Definitions.hex_40.hex_6f.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_StabilizerOrbitVolume_SdUniq
import Definitions.hex_21.hex_b6.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LevelStructures_EvalVOpen
import Theorems.hex_1b.hex_3e.Thm_MassDataLevelSSteps_EvalVW_isOpenMap_of_section
import Theorems.hex_0a.hex_7c.Thm_MassDataLevelSSteps_EvalVW_haMap_secHA
import Theorems.hex_a0.hex_bc.Thm_MassDataLevelSSteps_EvalVW_continuous_secHA
import Theorems.hex_99.hex_38.Thm_MassDataLevelSSteps_EvalVSpec_evalV_singleL
import Theorems.hex_1b.hex_9d.Thm_MassDataLevelSSteps_EvalVSpec_continuous_Jt_single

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
theorem _root_.solution : EvalVOpen := by
  intro I v
  exact EvalVW.isOpenMap_of_section _ (EvalVW.secHA I.cm.sig I.J (EvalVSpec.singleL_mul v))
    (EvalVW.continuous_secHA I.cm.sig I.J _ (EvalVSpec.continuous_Jt_single v))
    (EvalVW.haMap_secHA I.cm.sig I.J (EvalVSpec.singleL_mul v) (evalV I.F v) (EvalVSpec.evalV_singleL v))
end MassDataLevelSSteps
