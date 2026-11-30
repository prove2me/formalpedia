-- Prove2me | solution 1 for gelfCpt_closed
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T15:25:15.897304+00:00
-- url     : https://prove2.me/submissions/541f2496-84a0-4885-b31f-0d4e5a8c4a04

import Definitions.hex_42.hex_5b.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_UnitarySecondCountable_Assembly
import Definitions.hex_dd.hex_37.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CompactGelfandAverage_GelfCptOf
import Definitions.hex_ec.hex_9c.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_GelfSpan
import Definitions.hex_09.hex_78.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_GelfConv
import Definitions.hex_a4.hex_7d.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_UConjT
import Definitions.hex_7b.hex_65.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_CommMult
import Definitions.hex_88.hex_a6.Def_Formalism_PeriodIntegrals_ExplicitFormulaCounts_UMultOne
import Theorems.hex_17.hex_ba.Thm_PI_UnitaryGroupMassFormula_GelfCpt_gelfCpt_of
import Theorems.hex_65.hex_d5.Thm_gelfand_convolution_comm
import Theorems.hex_d6.hex_41.Thm_gelfand_integral_span


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

theorem _root_.solution : PI.UMultOne.GelfandCompact :=
  PI.UnitaryGroupMassFormula.GelfCpt.gelfCpt_of gelfand_integral_span gelfand_convolution_comm
