-- Prove2me | solution 1 for PI.AprimeInfW.constTest_of_polar_compact
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T09:40:08.109341+00:00
-- url     : https://prove2.me/submissions/bec2de84-60a1-4f76-871d-38139606311c

import Mathlib
import Definitions.hex_cb.hex_ef.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ArchimedeanOrbitMeasures_ConstTestOfPolarWh
import Definitions.hex_0e.hex_d5.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ArchimedeanOrbitMeasures_WittInfHolds
import Definitions.hex_e1.hex_2d.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ArchimedeanOrbitMeasures_ConstFin
import Theorems.hex_97.hex_cb.Thm_PI_AprimeInfW_constTest_of_polar
import Theorems.hex_27.hex_5f.Thm_PI_AprimeInfW_pushCont_of_compact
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
theorem solution (hP : PolarLoc) (hH : MassDataMassesW.HinfCompact) : ConstTest := by
  exact constTest_of_polar hP (pushCont_of_compact hH)
