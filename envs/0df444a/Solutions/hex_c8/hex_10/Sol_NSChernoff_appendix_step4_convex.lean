-- Prove2me | solution 1 for NSChernoff.appendix_step4_convex
-- status  : ACCEPTED   (prove)
-- author  : @fl-39
-- created : 2026-12-15T17:25:33.795543+00:00
-- url     : https://prove2.me/submissions/dd62a376-34e1-4f78-9bfe-e95b2c4e5a8c

import Mathlib
import Definitions.hex_47.hex_f1.Def_NSChernoff_Classical

open MeasureTheory NSChernoff
open scoped ENNReal

theorem solution {Ω : Type*} [MeasurableSpace Ω] (P0 P1 : Measure Ω)
    [IsProbabilityMeasure P0] [IsProbabilityMeasure P1] :
    ∀ s ∈ Set.Ioo (0 : ℝ) 1, ∀ t ∈ Set.Ioo (0 : ℝ) 1, ∀ θ ∈ Set.Icc (0 : ℝ) 1,
      affinity P0 P1 (θ * s + (1 - θ) * t) ≤
        affinity P0 P1 s ^ θ * affinity P0 P1 t ^ (1 - θ) := by
  intro s hs t ht θ hθ
  rcases eq_or_lt_of_le hθ.1 with rfl | hθ_pos
  · simp
  rcases eq_or_lt_of_le hθ.2 with rfl | hθ_lt
  · simp
  have h1θ_pos : 0 < 1 - θ := sub_pos.mpr hθ_lt
  have hconj : Real.HolderConjugate θ⁻¹ (1 - θ)⁻¹ := by
    rw [Real.holderConjugate_iff]
    refine ⟨?_, ?_⟩
    · exact one_lt_inv₀ hθ_pos |>.mpr hθ_lt
    · simp [add_sub_cancel]
  have hf_meas : AEMeasurable
      (fun ω => (dens1 P0 P1 ω ^ s * dens0 P0 P1 ω ^ (1 - s)) ^ θ) (P0 + P1) := by
    refine ((Measurable.pow_const (Measure.measurable_rnDeriv _ _) s).mul
      (Measurable.pow_const (Measure.measurable_rnDeriv _ _) (1 - s))).pow_const θ |>.aemeasurable
  have hg_meas : AEMeasurable
      (fun ω => (dens1 P0 P1 ω ^ t * dens0 P0 P1 ω ^ (1 - t)) ^ (1 - θ)) (P0 + P1) := by
    refine ((Measurable.pow_const (Measure.measurable_rnDeriv _ _) t).mul
      (Measurable.pow_const (Measure.measurable_rnDeriv _ _) (1 - t))).pow_const (1 - θ) |>.aemeasurable
  have h_eq : ∀ ω,
      dens1 P0 P1 ω ^ (θ * s + (1 - θ) * t) * dens0 P0 P1 ω ^ (1 - (θ * s + (1 - θ) * t)) =
      (dens1 P0 P1 ω ^ s * dens0 P0 P1 ω ^ (1 - s)) ^ θ *
        (dens1 P0 P1 ω ^ t * dens0 P0 P1 ω ^ (1 - t)) ^ (1 - θ) := by
    intro ω
    have h1s : 0 ≤ 1 - s := sub_nonneg.mpr hs.2.le
    have h1t : 0 ≤ 1 - t := sub_nonneg.mpr ht.2.le
    have h_exp : 1 - (θ * s + (1 - θ) * t) = θ * (1 - s) + (1 - θ) * (1 - t) := by ring
    rw [h_exp,
      ENNReal.rpow_add_of_nonneg _ _ (mul_nonneg hθ_pos.le hs.1.le) (mul_nonneg h1θ_pos.le ht.1.le),
      ENNReal.rpow_add_of_nonneg _ _ (mul_nonneg hθ_pos.le h1s) (mul_nonneg h1θ_pos.le h1t),
      ENNReal.mul_rpow_of_nonneg _ _ hθ_pos.le,
      ENNReal.mul_rpow_of_nonneg _ _ h1θ_pos.le,
      ← ENNReal.rpow_mul, ← ENNReal.rpow_mul, ← ENNReal.rpow_mul, ← ENNReal.rpow_mul]
    simp only [mul_comm s θ, mul_comm t (1 - θ), mul_comm (1 - s) θ, mul_comm (1 - t) (1 - θ)]
    ring
  unfold affinity
  calc ∫⁻ ω, dens1 P0 P1 ω ^ (θ * s + (1 - θ) * t) *
        dens0 P0 P1 ω ^ (1 - (θ * s + (1 - θ) * t)) ∂(P0 + P1)
      = ∫⁻ ω, (dens1 P0 P1 ω ^ s * dens0 P0 P1 ω ^ (1 - s)) ^ θ *
          (dens1 P0 P1 ω ^ t * dens0 P0 P1 ω ^ (1 - t)) ^ (1 - θ) ∂(P0 + P1) :=
        lintegral_congr h_eq
    _ ≤ (∫⁻ ω, ((dens1 P0 P1 ω ^ s * dens0 P0 P1 ω ^ (1 - s)) ^ θ) ^ θ⁻¹ ∂(P0 + P1)) ^
          (1 / θ⁻¹) *
        (∫⁻ ω, ((dens1 P0 P1 ω ^ t * dens0 P0 P1 ω ^ (1 - t)) ^ (1 - θ)) ^ (1 - θ)⁻¹ ∂(P0 + P1)) ^
          (1 / (1 - θ)⁻¹) :=
        ENNReal.lintegral_mul_le_Lp_mul_Lq (P0 + P1) hconj hf_meas hg_meas
    _ = (∫⁻ ω, dens1 P0 P1 ω ^ s * dens0 P0 P1 ω ^ (1 - s) ∂(P0 + P1)) ^ θ *
        (∫⁻ ω, dens1 P0 P1 ω ^ t * dens0 P0 P1 ω ^ (1 - t) ∂(P0 + P1)) ^ (1 - θ) := by
        simp only [one_div, inv_inv, ← ENNReal.rpow_mul, mul_inv_cancel₀ hθ_pos.ne',
          mul_inv_cancel₀ h1θ_pos.ne', ENNReal.rpow_one]
