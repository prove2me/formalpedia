-- Prove2me | solution 1 for PI.VolStabW.unfold_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T21:38:41.2288+00:00
-- url     : https://prove2.me/submissions/bd9f69d4-775e-4d4d-8877-38a6c2e61b6c

import Mathlib
import Definitions.hex_1f.hex_c5.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_WeilStabilizerVolume_UnfoldMain
import Definitions.hex_d3.hex_21.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_WeilStabilizerVolume_HformSmulLeft
import Definitions.hex_8a.hex_a9.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_WeilStabilizerVolume_FinTheta
import Definitions.hex_d6.hex_bf.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_WeilStabilizerVolume_UnimodStab
import Definitions.hex_30.hex_e9.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_WeilStabilizerVolume_TopoMeas
import Definitions.hex_30.hex_f9.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_WeilStabilizerVolume_TopoClose
import Definitions.hex_32.hex_4f.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_WeilStabilizerVolume_UnfoldFin
import Theorems.hex_82.hex_c5.Thm_PI_VolStabW_finTheta_holds
import Theorems.hex_be.hex_7a.Thm_PI_VolStabW_invInv_holds
import Theorems.hex_65.hex_cb.Thm_PI_VolStabW_measGrp_holds
import Theorems.hex_ef.hex_8d.Thm_PI_VolStabW_measOrb_holds
import Theorems.hex_28.hex_ee.Thm_PI_VolStabW_unfold_of
import Theorems.hex_96.hex_d8.Thm_PI_VolStabW_witt_holds


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PI PI.VolStabW
namespace PI.VolStabW
theorem _root_.solution : Unfold :=
  unfold_of witt_holds finTheta_holds invInv_holds measOrb_holds measGrp_holds
end PI.VolStabW
