-- Prove2me | solution 2 for PI.AprimeInfW.properOrb_of_compact
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-05T20:47:03.78226+00:00
-- url     : https://prove2.me/submissions/2abfe9f1-e232-43ef-871f-ebfbba1d380a

import Mathlib
import Definitions.hex_cb.hex_ef.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ArchimedeanOrbitMeasures_ConstTestOfPolarWh
import Definitions.hex_0e.hex_d5.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ArchimedeanOrbitMeasures_WittInfHolds
import Definitions.hex_e1.hex_2d.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ArchimedeanOrbitMeasures_ConstFin
import Theorems.hex_47.hex_c8.Thm_PI_AprimeInfW_invNbhd_holds
import Theorems.hex_94.hex_9a.Thm_PI_AprimeInfW_properOne_of
import Theorems.hex_d5.hex_05.Thm_PI_AprimeInfW_properOrb_of_one
import Theorems.hex_5b.hex_cd.Thm_PI_AprimeInfW_wittInf_holds


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PI PI.AprimeInfW
namespace PI.AprimeInfW
theorem _root_.solution (hH : MassDataMassesW.HinfCompact) : ProperOrb :=
  properOrb_of_one (properOne_of wittInf_holds hH) invNbhd_holds
end PI.AprimeInfW
