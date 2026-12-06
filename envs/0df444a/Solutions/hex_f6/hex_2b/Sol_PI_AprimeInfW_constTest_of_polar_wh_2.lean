-- Prove2me | solution 2 for PI.AprimeInfW.constTest_of_polar_wh
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T04:13:06.112071+00:00
-- url     : https://prove2.me/submissions/a2ee65f2-a3eb-4cc5-9f43-3ccaf808e654

import Mathlib
import Definitions.hex_09.hex_a0.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ArchimedeanOrbitMeasures_ProperW
import Definitions.hex_cb.hex_ef.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ArchimedeanOrbitMeasures_ConstTestOfPolarWh
import Theorems.hex_47.hex_c8.Thm_PI_AprimeInfW_invNbhd_holds
import Theorems.hex_71.hex_48.Thm_PI_AprimeInfW_constTest_of_polar_witt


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
open MeasureTheory Topology Formalism.BasicNotions Formalism.L2.SG.HidaSetting Formalism.L2.SG.RealObj Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.SG.Sub
  Formalism.L2.SG.TypedSets Formalism.L2.SG.Pf.NcReal
open scoped TensorProduct
namespace PI.AprimeInfW
theorem _root_.solution (hP : PolarLoc) (hW : WittInf) (hH : MassDataMassesW.HinfCompact) : ConstTest :=
  constTest_of_polar_witt hP hW hH invNbhd_holds
end PI.AprimeInfW
