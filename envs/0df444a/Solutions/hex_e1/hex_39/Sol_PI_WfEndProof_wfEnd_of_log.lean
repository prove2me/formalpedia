-- Prove2me | solution 1 for PI.WfEndProof.wfEnd_of_log
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-25T11:58:15.589562+00:00
-- url     : https://prove2.me/submissions/16ead3d8-19a4-40a1-b84c-6140e7bac6eb

import Definitions.hex_15.hex_33.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_WittEndomorphism_FlogConstantCoeff
import Definitions.hex_9a.hex_0c.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_WfRing
import Definitions.hex_70.hex_be.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_WfSubst
import Definitions.hex_9a.hex_b5.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_WittEndomorphism_WfEndOfLog
import Theorems.hex_dd.hex_28.Thm_PI_WfEndProof_wfEnd_of
import Theorems.hex_04.hex_6e.Thm_witt_ring_structure
import Theorems.hex_ad.hex_39.Thm_witt_substitution


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PI PI.WfEndProof
namespace PI.WfEndProof
theorem _root_.solution (hL : WfLog) : WfEnd := wfEnd_of witt_ring_structure witt_substitution hL
end PI.WfEndProof
