-- Prove2me | solution 2 for PI.AprimeInfW.unitsOpenTens
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T01:43:53.465143+00:00
-- url     : https://prove2.me/submissions/d9c38708-f431-4b48-8dde-0690b745972c

import Mathlib
import Definitions.hex_c4.hex_b3.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ArchimedeanOrbitMeasures_UnitsOpenTens
import Definitions.hex_cb.hex_ef.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ArchimedeanOrbitMeasures_ConstTestOfPolarWh
import Definitions.hex_3d.hex_bb.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ArchimedeanOrbitMeasures_FibOrbP
import Definitions.hex_b7.hex_30.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ArchimedeanOrbitMeasures_FibAllP
import Definitions.hex_10.hex_4c.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ArchimedeanOrbitMeasures_FibNear
import Theorems.hex_53.hex_74.Thm_PI_AprimeInfW_isOpen_units_tens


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
theorem _root_.solution : UnitsOpenTens := fun X => isOpen_units_tens X
end PI.AprimeInfW
