-- Prove2me | solution 1 for PI.VolStabS.volAA_of_lift
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T15:15:40.876131+00:00
-- url     : https://prove2.me/submissions/82b76387-1546-4c3f-adfe-eaaaf5b77092

import Mathlib
import Definitions.hex_69.hex_e5.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_StabilizerVolume_LocDensVol
import Definitions.hex_7a.hex_d5.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_StabilizerVolume_LocDensVolS
import Definitions.hex_6a.hex_8e.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_StabilizerVolume_LocDensSAInt
import Definitions.hex_fb.hex_4d.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_StabilizerVolume_LocDensVolTop
import Theorems.hex_7b.hex_4c.Thm_PI_VolStabS_volAA_of_chInf
import Theorems.hex_e2.hex_08.Thm_PI_VolStabS_chInf_of_lift


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PI PI.VolStabS
open VolAAW
namespace PI.VolStabS
theorem _root_.solution (hL : ChLift) : VolAA :=
  volAA_of_chInf (chInf_of_lift hL)
end PI.VolStabS
