-- Prove2me | solution 1 for DigitalPrivacy.DataStrategy.proof_thm1_case_psi_lt_Prho
-- status  : ACCEPTED   (prove)
-- author  : @jianyq
-- created : 2026-12-14T11:58:57.856175+00:00
-- url     : https://prove2.me/submissions/8823a7d3-7cd1-43fa-8f01-7c7fc5f53550

import Mathlib
import Definitions.hex_43.hex_fb.Def_DigitalPrivacy_DataStrategy_cInv
import Definitions.hex_14.hex_14.Def_DigitalPrivacy_DataStrategy_cH

open DigitalPrivacy.DataStrategy

theorem solution {β ρ P ψ : ℝ}
    (hβ0 : 0 ≤ β) (hβ1 : β < 1) (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1)
    (hP0 : 0 ≤ P) (hP1 : P ≤ 1) (hψ0 : 0 < ψ) (hψ : ψ < P * ρ) :
    ∀ ξ : ℝ, 0 < ξ → cInv β ρ P ξ < cH β ρ P ψ ξ := by
  intro ξ hξ
  let A := (1 + ρ * ξ) * (1 - P + P * ξ)
  let D := P + (1 - P) * ρ + 2 * ξ * P * ρ
  have hP : 0 < P := pos_of_mul_pos_left (hψ0.trans hψ) hρ0
  have hQ : 0 ≤ 1 - P := sub_nonneg.mpr hP1
  have hA : 0 < A := by unfold A; positivity
  have hD : 0 < D := by unfold D; positivity
  have hbound : 4 * ψ * A < D ^ 2 := by
    calc
      4 * ψ * A < 4 * (P * ρ) * A := by gcongr
      _ ≤ D ^ 2 := by
        apply sub_nonneg.mp
        rw [show D ^ 2 - 4 * (P * ρ) * A = (P - (1 - P) * ρ) ^ 2 by
          unfold D A
          ring]
        exact sq_nonneg _
  have hsqrt : 2 * A / D < Real.sqrt (A / ψ) := by
    apply Real.lt_sqrt_of_sq_lt
    rw [div_pow, div_lt_div_iff₀ (pow_pos hD 2) hψ0]
    calc
      (2 * A) ^ 2 * ψ = A * (4 * ψ * A) := by ring
      _ < A * D ^ 2 := mul_lt_mul_of_pos_left hbound hA
  unfold cInv cH
  apply mul_lt_mul_of_pos_left _ (one_div_pos.mpr (sub_pos.mpr hβ1))
  rw [show 1 / ψ * (1 + ρ * ξ) * (1 - P + P * ξ) = A / ψ by unfold A; ring]
  calc
    ξ * ((P + (1 - P) * ρ) * ξ + 2 * (1 - P)) / D =
        -ξ ^ 2 + ξ * (2 * A / D) := by
      field_simp
      unfold D A
      ring
    _ < -ξ ^ 2 + ξ * Real.sqrt (A / ψ) := by gcongr
