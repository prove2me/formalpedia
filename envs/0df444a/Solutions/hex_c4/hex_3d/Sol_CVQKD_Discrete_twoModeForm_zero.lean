-- Prove2me | solution 1 for CVQKD.Discrete.twoModeForm_zero
-- status  : ACCEPTED   (prove)
-- author  : @Anthony Leverrier
-- created : 2026-12-19T08:39:31.03931+00:00
-- url     : https://prove2.me/submissions/e6b30813-3e45-4474-aeee-82f2817048d9

import Definitions.hex_cb.hex_5a.Def_CVQKD_Compat_QuantumInfo
import Definitions.hex_4b.hex_42.Def_CVQKD_Discrete_Recovery_Field
import Definitions.hex_46.hex_ae.Def_CVQKD_Discrete_Recovery_Instrument
import Definitions.hex_6c.hex_34.Def_CVQKD_Discrete_Recovery_RecordKets
import Definitions.hex_2f.hex_19.Def_CVQKD_Discrete_Recovery_Spectator
import Definitions.hex_0d.hex_4b.Def_CVQKD_Fock_Occupation
import Definitions.hex_f3.hex_1c.Def_CVQKD_Heterodyne_Bra
import Definitions.hex_2c.hex_84.Def_CVQKD_Heterodyne_Coherent
import Definitions.hex_0c.hex_aa.Def_CVQKD_Heterodyne_Covariance
import Definitions.hex_59.hex_f9.Def_CVQKD_Heterodyne_RecordedMeasure
import Definitions.hex_4b.hex_d4.Def_CVQKD_Heterodyne_Resolution
import Definitions.hex_a2.hex_f8.Def_CVQKD_Purification_ABAction
import Definitions.hex_1e.hex_54.Def_CVQKD_VirtualSymmetry_Geometry
import Theorems.hex_15.hex_b4.Thm_CVQKD_Discrete_countable_energy
import Theorems.hex_6b.hex_4f.Thm_CVQKD_Discrete_integrable_record_mass
import Theorems.hex_85.hex_11.Thm_CVQKD_Discrete_mass_zero
import Theorems.hex_f8.hex_3d.Thm_CVQKD_Heterodyne_integral_recorded_opticalAmplitude_norm_sq

noncomputable section

section
/-! The continuous quadratic form and its normalization, including s = 0. -/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators ComplexConjugate ComplexOrder InnerProductSpace ENNReal Classical
open MeasureTheory CVQKD.Components CVQKD.Heterodyne CVQKD.Fock CVQKD.Purification CVQKD.VirtualSymmetry CVQKD.Invariant ContinuousLinearMap
namespace CVQKD.Discrete

variable {n m l : ℕ} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H]

private theorem scalar_resolution (v : Space (ABModes n)) :
    (∫⁻ z : Outcome n × Outcome n, mass (opticalAmplitude v (recordAmplitude n z.1 z.2))
      ∂volume.prod volume) = ENNReal.ofReal (Real.pi ^ (2 * n)) * mass v := by
  unfold mass
  rw [← ofReal_integral_eq_lintegral_ofReal (integrable_recorded_opticalAmplitude_norm_sq n v)
    (Filter.Eventually.of_forall fun _ => sq_nonneg _), integral_recorded_opticalAmplitude_norm_sq,
    ENNReal.ofReal_mul (by positivity)]

/-- A single vector occupies at most countably many spectator coordinates,
even when the full Hilbert basis is uncountable. -/
private theorem record_resolution (ψ : Joint n H) :
    (∫⁻ z, mass (recordVector ψ z) ∂volume.prod volume) =
      ENNReal.ofReal (Real.pi ^ (2 * n) * ‖ψ‖ ^ 2) := by
  obtain ⟨κ, b, _⟩ := exists_hilbertBasis (𝕜 := ℂ) (E := H)
  let v (k : κ) := eveCoordinate (b k) ψ
  let g (k : κ) (z : Outcome n × Outcome n) :=
    mass (opticalAmplitude (v k) (recordAmplitude n z.1 z.2))
  have he : ∑' k, mass (v k) = mass ψ := eveCoordinate_tsum_norm_sq b ψ
  have hr (z : Outcome n × Outcome n) : mass (recordVector ψ z) = ∑' k, g k z := by
    rw [mass, hilbertBasis_norm_sq_ofReal b]
    simp only [recordVector, inner_eveBra]
    rfl
  simp_rw [hr]
  rw [countable_energy (fun k => mass (v k)) (by rw [he]; exact ENNReal.ofReal_ne_top)
    g _ _]
  · simp_rw [show ∀ k, (∫⁻ z, g k z ∂volume.prod volume) =
        ENNReal.ofReal (Real.pi ^ (2 * n)) * mass (v k) from fun k => scalar_resolution (v k)]
    rw [ENNReal.tsum_mul_left, he, ENNReal.ofReal_mul (by positivity)]
    rfl
  · intro k
    exact (integrable_recorded_opticalAmplitude_norm_sq n (v k)).aemeasurable.ennreal_ofReal
  · intro k hk z
    simp [g, mass_zero hk, opticalAmplitude, mass]
end CVQKD.Discrete
end

/-! The continuous quadratic form and its normalization, including s = 0. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators ComplexConjugate ComplexOrder InnerProductSpace ENNReal Classical
open MeasureTheory CVQKD.Components CVQKD.Heterodyne CVQKD.Fock CVQKD.Purification CVQKD.VirtualSymmetry CVQKD.Invariant ContinuousLinearMap
open CVQKD
open CVQKD.Discrete
variable {n m l : ℕ} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H]

theorem solution (h a : ℝ) (ψ : Joint n H) :
    twoModeForm 0 h a ψ = ‖ψ‖ ^ 2 := by
  have he := record_resolution ψ
  unfold mass at he
  rw [← ofReal_integral_eq_lintegral_ofReal (integrable_record_mass ψ)
    (Filter.Eventually.of_forall fun _ => sq_nonneg _)] at he
  have hr := congrArg ENNReal.toReal he
  rw [ENNReal.toReal_ofReal (integral_nonneg (fun _ => sq_nonneg _)),
    ENNReal.toReal_ofReal (by positivity)] at hr
  simp only [twoModeForm, tiltedMass, neg_zero, zero_mul, Real.exp_zero, one_mul]
  rw [hr, ← mul_assoc, inv_pow, inv_mul_cancel₀ (pow_ne_zero _ Real.pi_ne_zero), one_mul]
