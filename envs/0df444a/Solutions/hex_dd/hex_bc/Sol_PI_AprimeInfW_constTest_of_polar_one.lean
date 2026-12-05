-- Prove2me | solution 1 for PI.AprimeInfW.constTest_of_polar_one
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T09:44:26.380672+00:00
-- url     : https://prove2.me/submissions/06fd3465-181e-4713-b581-b18f5c80567b

import Mathlib
import Definitions.hex_48.hex_e5.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ArchimedeanOrbitMeasures_ProperCut
import Definitions.hex_2e.hex_9e.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ArchimedeanOrbitMeasures_ProperOne
import Theorems.hex_14.hex_75.Thm_PI_AprimeInfW_constTest_of_polar_prop
import Theorems.hex_d5.hex_05.Thm_PI_AprimeInfW_properOrb_of_one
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
theorem solution (hP : PolarLoc) (h1 : ProperOne) (hI : InvNbhd) : ConstTest := by
  exact constTest_of_polar_prop hP (properOrb_of_one h1 hI)
