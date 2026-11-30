-- Prove2me | solution 1 for MarkovScattering.Spacetime.axialVelocityJump_shell
-- status  : ACCEPTED   (prove)
-- author  : @jleeg
-- created : 2026-11-30T04:42:25.992137+00:00
-- url     : https://prove2.me/submissions/12028898-68c3-42c7-aa27-267bf73e170c

import Theorems.hex_66.hex_28.Thm_MarkovScattering_Spacetime_axialPositiveEigenpair_iff_minkowski
import Definitions.hex_34.hex_e7.Def_MarkovScattering_AxialVelocityJumpShell

set_option autoImplicit false
open Set MeasureTheory MarkovScattering.Spacetime
noncomputable section

theorem solution (γ q : ℝ) (hγ : 0 < γ) :
    let E := Real.sqrt (γ ^ 2 + q ^ 2)
    |q| < E ∧ E ^ 2 - q ^ 2 = γ ^ 2 ∧
      ∃ f : AxialObservable, IsPositiveAxialEigenpair γ q E f := by
  dsimp
  have hsq : (Real.sqrt (γ ^ 2 + q ^ 2)) ^ 2 = γ ^ 2 + q ^ 2 :=
    Real.sq_sqrt (by positivity)
  have hE : |q| < Real.sqrt (γ ^ 2 + q ^ 2) := by
    have hnonneg := Real.sqrt_nonneg (γ ^ 2 + q ^ 2)
    rw [← sq_lt_sq₀ (abs_nonneg q) hnonneg, sq_abs, hsq]
    nlinarith only [sq_pos_of_pos hγ]
  have hmass : (Real.sqrt (γ ^ 2 + q ^ 2)) ^ 2 - q ^ 2 = γ ^ 2 := by rw [hsq]; ring
  exact ⟨hE, hmass, (axialPositiveEigenpair_iff_minkowski hγ).2 ⟨(abs_nonneg q).trans_lt hE, hmass⟩⟩
