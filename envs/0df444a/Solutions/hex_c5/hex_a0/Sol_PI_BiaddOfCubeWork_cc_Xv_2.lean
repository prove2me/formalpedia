-- Prove2me | solution 2 for PI.BiaddOfCubeWork.cc_Xv
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T16:57:48.068141+00:00
-- url     : https://prove2.me/submissions/eda2f451-62e2-4bb5-92c7-bfeb80adf15a

import Mathlib
import Definitions.hex_6f.hex_a8.Def_Formalism_PeriodIntegrals_BiaddOfCube
import Definitions.hex_8e.hex_93.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_BiadditiveCubes_ConstantCoeffLogEqZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Classical
open PI PI.BiaddOfCubeWork
open PI.BiaddOfCube
variable {p : ℕ} [Fact p.Prime]
variable {σ : Type*}
theorem solution (i : Fin 3) : MvPowerSeries.constantCoeff (Xv (p := p) i) = 0 := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
