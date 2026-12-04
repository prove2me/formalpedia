-- Prove2me | solution 1 for PI.AprimeInfW.orbUniq_of_compact
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T13:35:11.497537+00:00
-- url     : https://prove2.me/submissions/bed3e1b6-0b39-4267-bd10-4102d9aa01d6

import Mathlib
import Definitions.hex_4f.hex_f0.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ArchimedeanOrbitMeasures_OrbRepOf
import Definitions.hex_ff.hex_3a.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ArchimedeanOrbitMeasures_HaarUniqInfHolds
import Definitions.hex_c8.hex_6d.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ArchimedeanOrbitMeasures_KerMeasHolds
import Definitions.hex_0e.hex_d5.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ArchimedeanOrbitMeasures_WittInfHolds
import Definitions.hex_90.hex_5e.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ArchimedeanOrbitMeasures_OrbAll
import Theorems.hex_82.hex_2a.Thm_PI_AprimeInfW_orbUniq_of_witt
import Theorems.hex_5b.hex_cd.Thm_PI_AprimeInfW_wittInf_holds


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PI PI.AprimeInfW
namespace PI.AprimeInfW
theorem _root_.solution (hC : MassDataMassesW.HinfCompact) : OrbUniq :=
  orbUniq_of_witt wittInf_holds hC
end PI.AprimeInfW
