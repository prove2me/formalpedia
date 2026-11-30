-- Prove2me | solution 1 for PI.VolStabS.unfold_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T14:05:20.452428+00:00
-- url     : https://prove2.me/submissions/3ae89a37-99f3-4b5b-a594-9f92d6019f7c

import Mathlib
import Definitions.hex_c3.hex_b1.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_StabilizerVolume_UnfoldMain
import Definitions.hex_c6.hex_25.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_StabilizerVolume_HformSmulRight
import Definitions.hex_37.hex_f7.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_StabilizerVolume_FinTheta
import Definitions.hex_70.hex_eb.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_StabilizerVolume_UnimodStab
import Definitions.hex_bd.hex_d0.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_StabilizerVolume_TopoMeas
import Definitions.hex_52.hex_8a.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_StabilizerVolume_TopoClose
import Definitions.hex_a2.hex_be.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_StabilizerVolume_UnfoldFin
import Theorems.hex_a3.hex_6b.Thm_PI_VolStabS_finTheta_holds
import Theorems.hex_d1.hex_92.Thm_PI_VolStabS_invInv_holds
import Theorems.hex_c5.hex_e5.Thm_PI_VolStabS_measGrp_holds
import Theorems.hex_7f.hex_c6.Thm_PI_VolStabS_measOrb_holds
import Theorems.hex_91.hex_d5.Thm_PI_VolStabS_unfold_of
import Theorems.hex_37.hex_97.Thm_PI_VolStabS_witt_holds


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
theorem _root_.solution : Unfold :=
  unfold_of witt_holds finTheta_holds invInv_holds measOrb_holds measGrp_holds
end PI.VolStabS
