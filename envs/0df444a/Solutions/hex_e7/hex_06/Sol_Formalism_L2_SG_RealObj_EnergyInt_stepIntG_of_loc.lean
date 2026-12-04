-- Prove2me | solution 1 for Formalism.L2.SG.RealObj.EnergyInt.stepIntG_of_loc
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T01:25:10.495927+00:00
-- url     : https://prove2.me/submissions/44c74ad1-9cfe-4e21-956c-a849ae785ef6

import Mathlib
import Definitions.hex_1f.hex_1c.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_StepIntOf
import Definitions.hex_ea.hex_21.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_WuDecayAll
import Definitions.hex_a5.hex_6c.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_EnergyInt
import Theorems.hex_ac.hex_8a.Thm_Formalism_L2_SG_RealObj_EnergyInt_lint_prod
import Theorems.hex_55.hex_6a.Thm_Formalism_L2_SG_Pf_WuDec_lint_prod
import Theorems.hex_9c.hex_d5.Thm_Formalism_L2_SG_RealObj_StepIntOf_Steps_stIntOfLint


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory NumberField Formalism.BasicNotions Formalism.L2.SG.HidaSetting Formalism.L2.SG.RealObj
open scoped ENNReal
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.RealObj Formalism.L2.SG.RealObj.EnergyInt
namespace Formalism.L2.SG.RealObj.EnergyInt
theorem _root_.solution (h : LocOrbG) : StepIntG := by
  intro D hG X u u' sc hsc c hc γ hγ
  apply Formalism.L2.SG.RealObj.StepIntOf.Steps.stIntOfLint D X u u' γ
  rw [lint_prod]
  exact ENNReal.prod_lt_top fun v _ => h D hG X u u' sc hsc c hc γ hγ v
end Formalism.L2.SG.RealObj.EnergyInt
