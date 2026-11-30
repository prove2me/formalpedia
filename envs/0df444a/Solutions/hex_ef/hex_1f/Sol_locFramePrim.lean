-- Prove2me | solution 1 for locFramePrim
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T03:36:30.188428+00:00
-- url     : https://prove2.me/submissions/b5aecb47-af5e-47c7-a355-863fc58664a4

import Definitions.hex_ca.hex_5f.Def_Formalism_PeriodIntegrals_LocFramePrim
import Definitions.hex_d8.hex_2d.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalPrimitiveFrame_StepsTop
import Definitions.hex_a5.hex_f6.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalPrimitiveFrame_DiffLoc
import Definitions.hex_97.hex_71.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalPrimitiveFrame_DualFunctionalsExist
import Definitions.hex_c4.hex_e0.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalPrimitiveFrame_Assemble
import Definitions.hex_0d.hex_c1.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_LocFramePrim
import Theorems.hex_c3.hex_e7.Thm_PI_LocFramePrimWork_Steps_top
import Theorems.hex_e3.hex_57.Thm_PI_LocFramePrimWork_dualFunctionalsExist
import Theorems.hex_7b.hex_fc.Thm_PI_LocFramePrimWork_localDifferentPowerSpan
import Theorems.hex_6a.hex_14.Thm_PI_LocFramePrimWork_primitiveOfDualFunctionals


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

theorem _root_.solution : PI.LocFramePrim.Statement :=
  PI.LocFramePrimWork.Steps_top PI.LocFramePrimWork.localDifferentPowerSpan PI.LocFramePrimWork.dualFunctionalsExist
    PI.LocFramePrimWork.primitiveOfDualFunctionals
