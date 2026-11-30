-- Prove2me | solution 1 for GlobalTheory.Vacuum.Parity.even_im_hermitian_sub
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T07:08:20.07899+00:00
-- url     : https://prove2.me/submissions/20e5a5ff-08e8-4460-846d-d6d39a13a299

import Mathlib
import Definitions.hex_bc.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NormSumPairRankZeroOfCurveCoordNorm
import Definitions.hex_f2.hex_b3.Def_Formalism_PairingDivisors_StatementH
import Definitions.hex_2c.hex_32.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsPeriodPairIdealCurveLattice
import Definitions.hex_9a.hex_bc.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_LatticeCovolumePosAndSelfDual
import Definitions.hex_e5.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsIntegerMapEqHalfOneAddSqrt
import Definitions.hex_78.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_CmQuadraticFormEqAlternatingForm
import Theorems.hex_c2.hex_19.Thm_GlobalTheory_Vacuum_Parity_int_two
import Theorems.hex_8e.hex_49.Thm_GlobalTheory_Vacuum_Parity_coord_unique
import Theorems.hex_32.hex_9b.Thm_GlobalTheory_Vacuum_Parity_half_mem_iff
import Theorems.hex_c7.hex_d4.Thm_GlobalTheory_Vacuum_Parity_exists_sign
import Theorems.hex_f2.hex_95.Thm_GlobalTheory_Vacuum_Parity_cmQuadraticForm_eq_alternatingForm
import Theorems.hex_c8.hex_fc.Thm_GlobalTheory_Vacuum_Parity_cm_generator_sq_quadratic_eq
import Theorems.hex_ae.hex_cd.Thm_GlobalTheory_Vacuum_Parity_lamOf_stable
import Theorems.hex_bd.hex_98.Thm_GlobalTheory_CurveLattice_exists_periodPair_lamOf
import Theorems.hex_f0.hex_92.Thm_GlobalTheory_NormSum_exists_integer_map_eq_w0


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Classical Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.TaylorLogMetric Formalism.MainNotions.StandardLatticesGL3 GlobalTheory.NormSum
open scoped BigOperators
open GlobalTheory GlobalTheory.Vacuum GlobalTheory.Vacuum.Parity
namespace GlobalTheory.Vacuum.Parity
theorem _root_.solution : ∀ (D : D7), admG1 D → ∀ (cc : Ideal (𝓞 D.host.K)) (δ : ℂ), Crv D cc δ → ∀ t0, GL3Theta.IsTwoTorsionPointUnkilled D (lamOf D cc δ) t0 → t0 ∉ (lamOf D cc δ) ∧ ∀ ω ∈ (lamOf D cc δ), ∃ m k : ℤ, q1 D (lamOf D cc δ) ω = m ∧ gl3FieldFirst (lamOf D cc δ) ω (2 * t0) = k ∧ (Even (m + k) ↔ ω / 2 ∈ (lamOf D cc δ)) := by
  intro D _ cc δ hc t0 ht
  obtain ⟨L, hL⟩ := GlobalTheory.CurveLattice.exists_periodPair_lamOf D cc δ hc
  obtain ⟨α, hα⟩ := GlobalTheory.NormSum.exists_integer_map_eq_w0 D
  have hst : ∀ w ∈ lamOf D cc δ, w0 D * w ∈ lamOf D cc δ := fun w hw =>
    hα ▸ lamOf_stable D cc δ α w hw
  obtain ⟨ht1, ht2, ht3⟩ := ht
  refine ⟨fun h0 => ht2 (hst _ h0), fun ω hω => ?_⟩
  obtain ⟨e, he, hE⟩ := exists_sign L _ hL
  obtain ⟨n, hn⟩ := cm_generator_sq_quadratic_eq D
  obtain ⟨a, b, hab⟩ := PeriodPair.mem_lattice.1 ((hL _).1 (hst _ ((hL _).2 L.ω₁_mem_lattice)))
  obtain ⟨c, f, hcf⟩ := PeriodPair.mem_lattice.1 ((hL _).1 (hst _ ((hL _).2 L.ω₂_mem_lattice)))
  obtain ⟨r, s, hrs⟩ := PeriodPair.mem_lattice.1 ((hL _).1 ht1)
  obtain ⟨p, q, rfl⟩ := PeriodPair.mem_lattice.1 ((hL _).1 hω)
  have h12 := coord_unique L (p := a * a + b * c) (q := a * b + b * f) (p' := a - 2 * n) (q' := b) (by
    push_cast
    linear_combination (a + w0 D - 1) * hab + b * hcf + L.ω₁ * hn)
  have h34 := coord_unique L (p := c * a + f * c) (q := c * b + f * f) (p' := c) (q' := f - 2 * n) (by
    push_cast
    linear_combination c * hab + (f + w0 D - 1) * hcf + L.ω₂ * hn)
  have h5 : ¬ (Even (r * a + s * c) ∧ Even (r * b + s * f)) := by
    rw [← half_mem_iff L, ← hL]
    intro h
    apply ht2
    convert h using 1
    change w0 D * t0 = _
    push_cast
    linear_combination (-1 / 2 * r) * hab - 1 / 2 * s * hcf - 1 / 2 * w0 D * hrs
  have h6 : ¬ (Even (r - (r * a + s * c)) ∧ Even (s - (r * b + s * f))) := by
    rw [← half_mem_iff L, ← hL]
    intro h
    apply ht3
    convert h using 1
    have e1 : (1 - Complex.I * (Real.sqrt D.host.d : ℂ)) / 2 = 1 - w0 D := by rw [w0]; ring
    rw [e1]
    push_cast
    linear_combination (1 / 2 * r) * hab + 1 / 2 * s * hcf - 1 / 2 * (1 - w0 D) * hrs
  have hw : w0 D * ((p : ℂ) * L.ω₁ + q * L.ω₂) =
      ((p * a + q * c : ℤ) : ℂ) * L.ω₁ + ((p * b + q * f : ℤ) : ℂ) * L.ω₂ := by
    push_cast
    linear_combination -p * hab - q * hcf
  refine ⟨e * ((p * b + q * f) * p - (p * a + q * c) * q), e * (q * r - p * s), ?_, ?_, ?_⟩
  · rw [cmQuadraticForm_eq_alternatingForm, hw, hE]
  · rw [← hrs, hE]
  · rw [hL, half_mem_iff]
    exact int_two a b c f r s p q n e he h12.1 h12.2 h34.1 h34.2 h5 h6
end GlobalTheory.Vacuum.Parity
