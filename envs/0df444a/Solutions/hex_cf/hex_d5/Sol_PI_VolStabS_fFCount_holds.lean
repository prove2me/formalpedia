-- Prove2me | solution 1 for PI.VolStabS.fFCount_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-25T11:48:26.895918+00:00
-- url     : https://prove2.me/submissions/11c33034-3327-47ff-8539-ec570d065159

import Mathlib
import Definitions.hex_e6.hex_bd.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_StabilizerVolume_LocDensFFT
import Definitions.hex_0a.hex_2b.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_StabilizerVolume_LocDensFFIn
import Definitions.hex_c8.hex_16.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_StabilizerVolume_LocDensFFAll
import Theorems.hex_f3.hex_5f.Thm_PI_VolStabS_FFHS_fFInert_holds
import Theorems.hex_24.hex_4d.Thm_PI_VolStabS_fFCount_of_inert


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PI PI.VolStabS
namespace PI.VolStabS
theorem _root_.solution : FFCount := fFCount_of_inert FFHS.fFInert_holds
end PI.VolStabS
