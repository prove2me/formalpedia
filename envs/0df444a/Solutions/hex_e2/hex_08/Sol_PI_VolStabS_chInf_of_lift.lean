-- Prove2me | solution 1 for PI.VolStabS.chInf_of_lift
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-25T10:58:23.031001+00:00
-- url     : https://prove2.me/submissions/575261ec-0673-43b1-93b3-508a2f504ac7

import Mathlib
import Definitions.hex_15.hex_f7.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_StabilizerVolume_LocDensSAChar
import Definitions.hex_6a.hex_8e.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_StabilizerVolume_LocDensSAInt
import Theorems.hex_c3.hex_c9.Thm_PI_VolStabS_addIntF_holds
import Theorems.hex_d6.hex_48.Thm_PI_VolStabS_chInf_of


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField
open scoped nonZeroDivisors
open PI PI.VolStabS
namespace PI.VolStabS
theorem _root_.solution (hL : ChLift) : ChInf :=
  chInf_of hL addIntF_holds
end PI.VolStabS
