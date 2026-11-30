-- Prove2me | solution 1 for gelfand_integral_span
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T15:04:13.309584+00:00
-- url     : https://prove2.me/submissions/5a992d86-97b0-4f6d-bd9b-a93c8bd1c7fc

import Mathlib
import Definitions.hex_73.hex_96.Def_Formalism_PeriodIntegrals_UMultOne
import Definitions.hex_dc.hex_a3.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_IntegralSpanAlgebra_IntegralSpan
import Definitions.hex_ec.hex_9c.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_GelfSpan
import Theorems.hex_ac.hex_81.Thm_P2M_PI_UMultOne_GelfSpanWork_intSpan__4fda01d817be


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

theorem _root_.solution : PI.UMultOne.IntSpan := PI.UMultOne.GelfSpanWork.intSpan'
