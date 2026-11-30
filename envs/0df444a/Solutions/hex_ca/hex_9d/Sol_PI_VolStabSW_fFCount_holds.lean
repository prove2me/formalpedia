-- Prove2me | solution 1 for PI.VolStabSW.fFCount_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T00:30:51.717435+00:00
-- url     : https://prove2.me/submissions/f169561d-b486-4186-a266-38bd3640864c

import Mathlib
import Definitions.hex_c4.hex_3a.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_StabilizerOrbitVolume_LocDensFFT
import Definitions.hex_08.hex_39.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_StabilizerOrbitVolume_LocDensFFIn
import Definitions.hex_1e.hex_ac.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_StabilizerOrbitVolume_LocDensFFAll
import Theorems.hex_7b.hex_1f.Thm_PI_VolStabSW_FFHS_fFInert_holds
import Theorems.hex_88.hex_c7.Thm_PI_VolStabSW_fFCount_of_inert


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PI PI.VolStabSW
namespace PI.VolStabSW
theorem _root_.solution : FFCount := fFCount_of_inert FFHS.fFInert_holds
end PI.VolStabSW
