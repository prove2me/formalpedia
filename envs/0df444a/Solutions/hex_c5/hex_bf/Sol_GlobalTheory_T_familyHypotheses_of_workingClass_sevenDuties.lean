-- Prove2me | solution 1 for GlobalTheory.T.familyHypotheses_of_workingClass_sevenDuties
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T00:35:53.033592+00:00
-- url     : https://prove2.me/submissions/07ce3688-9e13-497b-9ab0-8badc12b3d3f

import Mathlib
import Definitions.hex_32.hex_85.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FamilyHypothesesOfWorkingClassSevenDuties
import Definitions.hex_aa.hex_4a.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_ValidForConstructedPointClassesEventuallyWorking
import Definitions.hex_89.hex_c5.Def_Development_AbelianVarietyTheory_Definitions_Divisors_TupleReadBaseTupleEqFamily
import Definitions.hex_99.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FamilyHypothesesOfWorkingClassSevenDutiesStatement
import Theorems.hex_9e.hex_2c.Thm_Formalism_FourierDecayAlt_P_Qx6_HatData_Rep_apply
import Theorems.hex_b8.hex_ae.Thm_GlobalTheory_BigTop_famHyp_of_working_duty
import Theorems.hex_37.hex_f3.Thm_GlobalTheory_DimPartsCompare_DimPartsAny_first


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions GlobalTheory.EX
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (𝒜 : FamClass) (eps : ℝ) (Fm : FamP eps), GlobalTheory.Fc.W3 𝒜 Fm → GlobalTheory.EX.DQ.Duty7 Fm → GlobalTheory.BigTop.FamHyp Fm := by
  first | exact @GlobalTheory.BigTop.famHyp_of_working_duty | exact GlobalTheory.BigTop.famHyp_of_working_duty | (intros; apply GlobalTheory.BigTop.famHyp_of_working_duty <;> assumption)
end _root_.GlobalTheory.T
