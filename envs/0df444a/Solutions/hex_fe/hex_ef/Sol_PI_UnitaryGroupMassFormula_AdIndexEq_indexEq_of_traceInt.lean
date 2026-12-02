-- Prove2me | solution 1 for PI.UnitaryGroupMassFormula.AdIndexEq.indexEq_of_traceInt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-02T10:15:31.432248+00:00
-- url     : https://prove2.me/submissions/7a62e6ad-4698-46ad-80a4-ff73a67d67c4

import Definitions.hex_3e.hex_3e.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_AdelicIndexEquality_Partial
import Definitions.hex_dc.hex_e7.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_AdelicIndexEquality_GLDelta
import Definitions.hex_d2.hex_36.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_AdelicIndexEquality_InertPow
import Definitions.hex_3a.hex_1f.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_AdelicIndexEquality_IndexEqOfTraceInt
import Theorems.hex_2e.hex_33.Thm_PI_UnitaryGroupMassFormula_AdIndexEq_gl_character
import Theorems.hex_c8.hex_02.Thm_PI_UnitaryGroupMassFormula_AdIndexEq_indexEq_of_open
import Theorems.hex_fd.hex_d6.Thm_PI_UnitaryGroupMassFormula_AdIndexEq_qReflPow_of


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PI PI.UnitaryGroupMassFormula PI.UnitaryGroupMassFormula.AdIndexEq
namespace PI.UnitaryGroupMassFormula.AdIndexEq
theorem _root_.solution (h : TraceInt) : PI.AdIndexEq.IndexEq :=
  indexEq_of_open gl_character (qReflPow_of h)
end PI.UnitaryGroupMassFormula.AdIndexEq
