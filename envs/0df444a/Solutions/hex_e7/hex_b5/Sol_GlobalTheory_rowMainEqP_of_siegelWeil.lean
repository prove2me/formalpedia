-- Prove2me | solution 1 for GlobalTheory.rowMainEqP_of_siegelWeil
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-19T00:29:19.203235+00:00
-- url     : https://prove2.me/submissions/78c1e4db-4d41-4fc6-8f38-48571968a61e

import Mathlib
import Definitions.hex_88.hex_bb.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RowsPos
import Definitions.hex_fc.hex_42.Def_Formalism_UnipotentAdelicQuotients_SiegelWeilUnitaryConvergent
import Definitions.hex_e3.hex_13.Def_CompanionTheory_AutomorphicTheory_UniformLocalFormulas_Closed
import Definitions.hex_6b.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_StepChoiceConstantsCOfSiegelWeilAtInfinity
import Definitions.hex_95.hex_70.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_RowMainEqPOfSiegelWeilConstants
import Definitions.hex_5e.hex_37.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_RowMainEqPOfSiegelWeil
import Theorems.hex_e1.hex_a7.Thm_CompanionTheory_Lime_BM_uniqGap_holds
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_6c.hex_43.Thm_Formalism_L2_SG_RealObj_EnergyConvJ_BM_realObj_inInfinityX_jsz
import Theorems.hex_54.hex_39.Thm_Formalism_L2_SG_RealObj_EnergyConvJ_realObj_inInfinityX_jsz
import Theorems.hex_15.hex_9c.Thm_Formalism_MainStatements_RowRest_bDat_theoremB_global
import Theorems.hex_15.hex_77.Thm_GlobalTheory_St_stepChoiceDataC_of_siegelWeil_inInfinity
import Theorems.hex_e8.hex_5d.Thm_GlobalTheory_rowMainEqP_of_siegelWeil_of_stepChoice


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory
namespace GlobalTheory
theorem _root_.solution :
    HeckeCharacterZeroLocus.SiegelWeilU.SiegelWeilUnitaryConvergent → Formalism.L2.SG.RowsPos.RowMainEqP :=
  fun h => GlobalTheory.rowMainEqP_of_siegelWeil_of_stepChoice h
    (GlobalTheory.St.stepChoiceDataC_of_siegelWeil_inInfinity h
      (fun _ X u u' hg => Formalism.L2.SG.RealObj.EnergyConvJ.BM.realObj_inInfinityX_jsz
        CompanionTheory.Lime.BM.uniqGap_holds hg X u u' 1 one_pos))
    Formalism.MainStatements.RowRest.bDat_theoremB_global
end GlobalTheory
