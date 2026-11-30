-- Prove2me | solution 1 for PI.UnitaryGroupMassFormula.CntFormula.orbit_count_first_stage
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T13:57:33.578474+00:00
-- url     : https://prove2.me/submissions/1f9574f3-5b59-4912-bf24-acee5d02a869

import Mathlib
import Definitions.hex_20.hex_62.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CountingFormula_OFRepTop
import Definitions.hex_af.hex_9f.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CountingFormula_OFRepRank
import Definitions.hex_e8.hex_bb.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CountingFormula_OFRepFin
import Definitions.hex_37.hex_da.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CountingFormula_Stage1OfUnipotentIntegralIsGroup
import Definitions.hex_5b.hex_f8.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CountingFormula_TransMemUnipotentIntegral
import Definitions.hex_53.hex_d4.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CountingFormula_OFRepAll
import Theorems.hex_75.hex_46.Thm_PI_UnitaryGroupMassFormula_CntFormula_stage1_of_unipotentIntegralIsGroup
import Theorems.hex_6a.hex_4e.Thm_PI_UnitaryGroupMassFormula_CntFormula_unipotent_integral_isGroup


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PI PI.UnitaryGroupMassFormula PI.UnitaryGroupMassFormula.CntFormula
namespace PI.UnitaryGroupMassFormula.CntFormula
theorem _root_.solution : Stage1 := stage1_of_unipotentIntegralIsGroup unipotent_integral_isGroup
end PI.UnitaryGroupMassFormula.CntFormula
