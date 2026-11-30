-- Prove2me | solution 1 for PI.VolStabS.submLocal_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T12:49:52.112047+00:00
-- url     : https://prove2.me/submissions/39a8ce9c-c863-4203-8240-e5fac7986f23

import Mathlib
import Definitions.hex_c2.hex_f4.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_StabilizerVolume_DensInfCV
import Definitions.hex_7e.hex_ab.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_StabilizerVolume_DensInfTop
import Theorems.hex_a7.hex_0b.Thm_PI_VolStabS_changeVar_holds
import Theorems.hex_b9.hex_64.Thm_PI_VolStabS_linDens_holds
import Theorems.hex_fb.hex_6d.Thm_PI_VolStabS_submLocal_of


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PI PI.VolStabS
namespace PI.VolStabS
theorem _root_.solution : SubmLocal := submLocal_of linDens_holds changeVar_holds
end PI.VolStabS
