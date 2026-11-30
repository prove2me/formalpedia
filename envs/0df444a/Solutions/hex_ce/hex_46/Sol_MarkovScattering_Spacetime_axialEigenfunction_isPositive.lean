-- Prove2me | solution 1 for MarkovScattering.Spacetime.axialEigenfunction_isPositive
-- status  : ACCEPTED   (prove)
-- author  : @jleeg
-- created : 2026-11-30T04:40:09.72943+00:00
-- url     : https://prove2.me/submissions/74918313-417d-42ab-8889-70fee43627dd

import Theorems.hex_67.hex_b2.Thm_MarkovScattering_Spacetime_axialDoppler_pos
import Theorems.hex_c7.hex_a2.Thm_MarkovScattering_Spacetime_axialRedraw_reciprocal_square
import Definitions.hex_34.hex_e7.Def_MarkovScattering_AxialVelocityJumpShell

set_option autoImplicit false
open Set MeasureTheory MarkovScattering.Spacetime
noncomputable section

theorem solution {γ E q : ℝ} (hγ : 0 < γ) (hE : |q| < E)
    (hmass : E ^ 2 - q ^ 2 = γ ^ 2) :
    IsPositiveAxialEigenpair γ q E (axialEigenfunction γ E q) := by
  intro c hc
  have hD := axialDoppler_pos hE hc
  have hr : axialRedraw (axialEigenfunction γ E q).1 = 1 / γ ^ 2 := by
    change axialRedraw (fun c => 1 / (E - q * c) ^ 2) = _
    rw [axialRedraw_reciprocal_square hE, hmass]
  refine ⟨one_div_pos.mpr (pow_pos hD _), one_div_pos.mpr (mul_pos hγ hD), ?_, ?_⟩
  · simp only [axialTiltedGenerator, axialEigenfunction]
    field_simp [hγ.ne', hD.ne']
    ring
  · change γ * (axialRedraw (axialEigenfunction γ E q).1 - (axialEigenfunction γ E q).2 c) + q * c * (axialEigenfunction γ E q).2 c = (E - γ) * (axialEigenfunction γ E q).2 c
    rw [hr]
    dsimp [axialEigenfunction]
    field_simp [hγ.ne', hD.ne']
    ring
