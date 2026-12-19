-- Prove2me | solution 1 for CVQKD.Discrete.upperDensity_integral
-- status  : ACCEPTED   (prove)
-- author  : @Anthony Leverrier
-- created : 2026-12-19T08:41:11.064182+00:00
-- url     : https://prove2.me/submissions/d1ade83b-8168-4607-8bed-988e2ca7e60c

import Definitions.hex_4b.hex_42.Def_CVQKD_Discrete_Recovery_Field
import Definitions.hex_46.hex_ae.Def_CVQKD_Discrete_Recovery_Instrument
import Definitions.hex_6c.hex_34.Def_CVQKD_Discrete_Recovery_RecordKets
import Definitions.hex_2f.hex_19.Def_CVQKD_Discrete_Recovery_Spectator
import Definitions.hex_80.hex_71.Def_CVQKD_Discrete_Recovery_TensorScore
import Definitions.hex_0d.hex_4b.Def_CVQKD_Fock_Occupation
import Definitions.hex_a2.hex_f8.Def_CVQKD_Purification_ABAction
import Definitions.hex_1e.hex_54.Def_CVQKD_VirtualSymmetry_Geometry
import Theorems.hex_18.hex_b0.Thm_CVQKD_Discrete_fieldPrice_formula
import Theorems.hex_1f.hex_11.Thm_CVQKD_Discrete_integrable_tiltedMass

noncomputable section

/-! The continuous quadratic form and its normalization, including s = 0. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators ComplexConjugate ComplexOrder InnerProductSpace ENNReal Classical
open MeasureTheory CVQKD.Components CVQKD.Heterodyne CVQKD.Fock CVQKD.Purification CVQKD.VirtualSymmetry CVQKD.Invariant ContinuousLinearMap
open CVQKD
open CVQKD.Discrete
variable {n m l : ℕ} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H]

theorem solution {s h a : ℝ} (hs : 0 ≤ s) (ha : a ^ 2 ≤ h) (ψ : Joint n H) :
    (∫⁻ z, upperDensity s h a ψ (ContinuousLinearMap.id ℂ H) z ∂volume.prod volume) =
      ENNReal.ofReal ((Real.pi⁻¹) ^ n * ∫ z, tiltedMass s h a ψ z ∂volume.prod volume) := by
  rw [ENNReal.ofReal_mul (by positivity), ofReal_integral_eq_lintegral_ofReal
    (integrable_tiltedMass hs ha ψ) (Filter.Eventually.of_forall fun _ => by
      change 0 ≤ tiltedMass _ _ _ _ _; unfold tiltedMass; positivity),
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply lintegral_congr
  intro z
  rw [upperDensity, fieldPrice_formula, tiltedMass, ENNReal.ofReal_mul (Real.exp_pos _).le,
    ENNReal.ofReal_pow (by positivity), mul_assoc]
  rfl
