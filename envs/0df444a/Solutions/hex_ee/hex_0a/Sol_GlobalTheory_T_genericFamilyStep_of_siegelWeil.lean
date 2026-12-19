-- Prove2me | solution 1 for GlobalTheory.T.genericFamilyStep_of_siegelWeil
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-18T23:25:25.157178+00:00
-- url     : https://prove2.me/submissions/518e65ae-2647-43cf-8e2e-8ae3c3e53514

import Mathlib
import Definitions.hex_d1.hex_64.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_GenericFamilyStepOfSiegelWeil
import Definitions.hex_ea.hex_be.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_MainEqFam
import Definitions.hex_d7.hex_58.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_StabilizerVolume_InVolumesAtOfSWS
import Definitions.hex_a0.hex_03.Def_Development_AbelianVarietyTheory_Statements_CuspFrameWeights_FamilyGroupSumFactorsWeightAmplitude
import Definitions.hex_43.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_GenericFamilyStepOfSiegelWeilStatement
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_9e.hex_2c.Thm_Formalism_FourierDecayAlt_P_Qx6_HatData_Rep_apply
import Theorems.hex_87.hex_bd.Thm_GlobalTheory_SnFamTop_stepFamG_of_SWXS


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.SnFam
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : PI.VolStabS.MassDataS.SWXS → Formalism.L2.SG.Pf.MainEqFam.StepFamG := by
  first | exact @GlobalTheory.SnFamTop.stepFamG_of_SWXS | exact GlobalTheory.SnFamTop.stepFamG_of_SWXS | (intros; apply GlobalTheory.SnFamTop.stepFamG_of_SWXS <;> assumption)
end _root_.GlobalTheory.T
