-- Prove2me | solution 2 for PI.PhiCubeOfFactor.Wk.logMv_eq
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T15:22:41.936039+00:00
-- url     : https://prove2.me/submissions/b7e12445-88ab-4650-b617-b03d839bc7fd

import Definitions.hex_8d.hex_12.Def_Formalism_PeriodIntegrals_PhiCubeOfFactor
import Definitions.hex_46.hex_58.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_FormalGroupCommon_CoeffSingleLg
import Definitions.hex_93.hex_2d.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ExponentialFactorIdentity_ExpMvEq
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PI PI.PhiCubeOfFactor PI.PhiCubeOfFactor.Wk
open PI.PhiCubeOfFactor MvPowerSeries PI.FglShared
variable {p : ℕ} [Fact p.Prime]
theorem solution {σ : Type} (F : MvPowerSeries σ ℂ_[p]) : logMv F = logS F := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
