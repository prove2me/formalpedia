-- Prove2me | solution 1 for MarkovScattering.Spacetime.velocityJump_iff_future_shell
-- status  : ACCEPTED   (prove)
-- author  : @jleeg
-- created : 2026-11-30T04:42:26.17401+00:00
-- url     : https://prove2.me/submissions/86d7d2f6-16b1-4e6d-9256-c28a4edcf768

import Theorems.hex_66.hex_28.Thm_MarkovScattering_Spacetime_axialPositiveEigenpair_iff_minkowski
import Definitions.hex_34.hex_e7.Def_MarkovScattering_AxialVelocityJumpShell

set_option autoImplicit false
open Set MeasureTheory MarkovScattering.Spacetime
noncomputable section

theorem solution {γ : ℝ} (hγ : 0 < γ) (p : EnergyMomentum) :
    HasAxialVelocityJumpEigenpair γ p ↔ 0 < p.energy ∧ p.square = γ ^ 2 := by
  unfold HasAxialVelocityJumpEigenpair
  rw [axialPositiveEigenpair_iff_minkowski hγ, Real.sq_sqrt]
  · rfl
  · unfold SpatialVector.square
    positivity
