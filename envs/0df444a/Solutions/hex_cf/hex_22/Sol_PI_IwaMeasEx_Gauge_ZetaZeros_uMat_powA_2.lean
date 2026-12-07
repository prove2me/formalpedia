-- Prove2me | solution 2 for PI.IwaMeasEx.Gauge.ZetaZeros.uMat_powA
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T11:10:01.205843+00:00
-- url     : https://prove2.me/submissions/504bf923-26db-4de3-9c78-97b5dd8fcd8e

import Definitions.hex_7e.hex_52.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_IwasawaMeasureExistence_RiemHaarOfSteps
import Definitions.hex_c9.hex_43.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_IwasawaMeasureExistence_NormExpSubOneSubLe
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PI PI.IwaMeasEx PI.IwaMeasEx.Gauge PI.IwaMeasEx.Gauge.ZetaZeros
open Filter Topology Formalism.MainNotions.S
theorem solution {n : ℕ} {ε : Fin n → Bool} (g : Formalism.REAL.UJ ε) (k : ℕ) : uMat (g ^ k) = uMat g ^ k := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
