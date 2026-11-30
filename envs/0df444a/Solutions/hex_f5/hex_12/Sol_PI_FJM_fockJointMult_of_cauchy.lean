-- Prove2me | solution 1 for PI.FJM.fockJointMult_of_cauchy
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T12:10:02.432134+00:00
-- url     : https://prove2.me/submissions/b96dfd2a-8fdb-42a2-a4d2-cc32dc616675

import Definitions.hex_78.hex_d8.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_FockJointMultiplicity_ShapeFromFacts
import Definitions.hex_90.hex_42.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_FockJointMultiplicity_VarsZeroOfSupported
import Definitions.hex_8f.hex_3d.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_FockJointMultiplicity_IsBlockHighestWeight
import Definitions.hex_7f.hex_81.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_FockJointMultiplicity_MinDeg
import Definitions.hex_9b.hex_2f.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_FockJointMultiplicity_ShapeProdVarMatNeZero
import Definitions.hex_2e.hex_0d.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_FockJointMultiplicity_ExistFin
import Definitions.hex_a2.hex_e0.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_FockJointMultiplicity_LoweringPartRightActionInlInr
import Definitions.hex_26.hex_f3.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_FockJointMultiplicity_FockJointMultOfCauchy
import Theorems.hex_26.hex_26.Thm_PI_FJM_shapeOf_of_cauchy
import Theorems.hex_7f.hex_71.Thm_PI_FJM_rankLe_of_cauchy
import Theorems.hex_68.hex_03.Thm_PI_FJMD_shapeVector_ne_zero
import Theorems.hex_00.hex_09.Thm_PI_FJMD_vecJ_of
import Theorems.hex_e5.hex_c5.Thm_PI_FJMX_vecHW1_of
import Theorems.hex_1b.hex_a1.Thm_PI_FJMX_vecHW2_of
import Theorems.hex_29.hex_cc.Thm_PI_FJM_exist_of
import Theorems.hex_3e.hex_68.Thm_PI_FJM_jointHarmonicsIffLaplacians
import Theorems.hex_13.hex_cc.Thm_PI_FJM_jointMult_of
import Theorems.hex_ba.hex_af.Thm_PI_FJM_leftDiagonalActionFormula
import Theorems.hex_a4.hex_c4.Thm_PI_FJM_leftOffDiagonalActionFormula
import Theorems.hex_c0.hex_1e.Thm_PI_FJM_rightDiagonalActionFormula
import Theorems.hex_f7.hex_97.Thm_PI_FJM_rightOffDiagonalActionFormula
import Theorems.hex_4b.hex_51.Thm_PI_WFJM_jointHarmonicsIffLaplacians
import Theorems.hex_b9.hex_ac.Thm_PI_WFJM_leftDiagonalActionFormula
import Theorems.hex_13.hex_19.Thm_PI_WFJM_leftOffDiagonalActionFormula
import Theorems.hex_23.hex_42.Thm_PI_WFJM_rightDiagonalActionFormula
import Theorems.hex_2d.hex_84.Thm_PI_WFJM_rightOffDiagonalActionFormula


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix FockH1Action MvPolynomial
open PI PI.FJM
namespace PI.FJM
theorem _root_.solution (hC : CauchyHW) : PI.FockDegreeTwoParts.JointMult := jointMult_of
    (exist_of PI.FJMD.shapeVector_ne_zero (PI.FJMD.vecJ_of jointHarmonicsIffLaplacians) (PI.FJMX.vecHW1_of leftDiagonalActionFormula leftOffDiagonalActionFormula)
      (PI.FJMX.vecHW2_of rightDiagonalActionFormula rightOffDiagonalActionFormula))
    (shapeOf_of_cauchy hC) (rankLe_of_cauchy hC)
end PI.FJM
