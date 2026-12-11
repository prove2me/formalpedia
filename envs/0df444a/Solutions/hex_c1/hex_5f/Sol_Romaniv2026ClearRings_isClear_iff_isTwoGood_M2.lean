-- Prove2me | solution 1 for Romaniv2026ClearRings.isClear_iff_isTwoGood_M2
-- status  : ACCEPTED   (prove)
-- author  : @Songyang Zhang
-- created : 2026-12-11T04:24:41.111608+00:00
-- url     : https://prove2.me/submissions/13aef462-33f2-41c5-8c83-549e0eed38ba

import Definitions.hex_e2.hex_3d.Def_Romaniv2026ClearRings_Defs
import Mathlib

namespace RomAux

open Matrix Romaniv2026ClearRings

theorem mat2_ext {R : Type} {A B : Matrix (Fin 2) (Fin 2) R} (h00 : A 0 0 = B 0 0) (h01 : A 0 1 = B 0 1)
    (h10 : A 1 0 = B 1 0) (h11 : A 1 1 = B 1 1) : A = B := by
  ext i j
  fin_cases i <;> fin_cases j <;> assumption

variable {R : Type} [Ring R]

/-- The triangular matrix `[[t, w], [0, 1]]` is a sum of two units, over any ring. -/
theorem tri_twoGood (t w : R) : IsTwoGood (!![t, w; 0, 1] : Matrix (Fin 2) (Fin 2) R) := by
  refine ⟨!![t - w, 1; -1, 0], !![w, w - 1; 1, 1], ?_, ?_, ?_⟩
  · refine ⟨⟨!![t - w, 1; -1, 0], !![0, -1; 1, t - w], ?_, ?_⟩, rfl⟩
    · apply mat2_ext <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
    · apply mat2_ext <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
  · refine ⟨⟨!![w, w - 1; 1, 1], !![1, 1 - w; -1, w], ?_, ?_⟩, rfl⟩
    · apply mat2_ext
      · simp [Matrix.mul_apply, Fin.sum_univ_two]
      · simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val',
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, Matrix.one_apply_ne,
          ne_eq, zero_ne_one, not_false_eq_true]
        noncomm_ring
      · simp [Matrix.mul_apply, Fin.sum_univ_two]
      · simp [Matrix.mul_apply, Fin.sum_univ_two]
    · apply mat2_ext <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
  · apply mat2_ext <;> simp

/-- Every unit of `M₂(R)` is a sum of two units. -/
theorem unit_twoGood (U : Matrix (Fin 2) (Fin 2) R) (hU : IsUnit U) : IsTwoGood U := by
  obtain ⟨V1, V2, h1, h2, h⟩ := tri_twoGood (1 : R) 0
  have h1' : (1 : Matrix (Fin 2) (Fin 2) R) = V1 + V2 := by
    rw [← h]
    apply mat2_ext <;> simp
  refine ⟨U * V1, U * V2, hU.mul h1, hU.mul h2, ?_⟩
  rw [← mul_add, ← h1', mul_one]

end RomAux

open Romaniv2026ClearRings
open Matrix

theorem solution {R : Type} [Ring R]
    (hR : ∀ E : Matrix (Fin 2) (Fin 2) R, IsIdempotentElem E → E ≠ 0 → E ≠ 1 →
      ∃ P Q : Matrix (Fin 2) (Fin 2) R, P * Q = 1 ∧ Q * P = 1 ∧ P * E * Q = !![1, 0; 0, 0])
    (A : Matrix (Fin 2) (Fin 2) R) : IsClear A ↔ IsTwoGood A := by
  constructor
  · rintro ⟨r, u, ⟨v, hv, hrvr⟩, hu, rfl⟩
    have hE : IsIdempotentElem (r * v) := by
      unfold IsIdempotentElem
      rw [← mul_assoc, hrvr]
    obtain ⟨v', hvv', hv'v⟩ : ∃ v', v * v' = 1 ∧ v' * v = 1 := by
      obtain ⟨vu, rfl⟩ := hv
      exact ⟨↑vu⁻¹, vu.mul_inv, vu.inv_mul⟩
    obtain ⟨u', huu', hu'u⟩ : ∃ u', u * u' = 1 ∧ u' * u = 1 := by
      obtain ⟨uu, rfl⟩ := hu
      exact ⟨↑uu⁻¹, uu.mul_inv, uu.inv_mul⟩
    have hr : r = r * v * v' := by rw [mul_assoc, hvv', mul_one]
    by_cases h0 : r * v = 0
    · have hr0 : r = 0 := by rw [hr, h0, zero_mul]
      rw [hr0, zero_add]
      exact RomAux.unit_twoGood u hu
    by_cases h1 : r * v = 1
    · have hrv' : r = v' := by rw [hr, h1, one_mul]
      have hru : IsUnit r := by
        rw [hrv']
        exact ⟨⟨v', v, hv'v, hvv'⟩, rfl⟩
      exact ⟨r, u, hru, hu, rfl⟩
    · obtain ⟨P, Q, hPQ, hQP, hPEQ⟩ := hR (r * v) hE h0 h1
      obtain ⟨W, hW⟩ : ∃ W, W = P * v' * u' * Q := ⟨_, rfl⟩
      obtain ⟨V1, V2, hV1, hV2, hT⟩ := RomAux.tri_twoGood (1 + W 0 0) (W 0 1)
      have hPu : IsUnit P := ⟨⟨P, Q, hPQ, hQP⟩, rfl⟩
      have hQu : IsUnit Q := ⟨⟨Q, P, hQP, hPQ⟩, rfl⟩
      refine ⟨Q * V1 * P * u, Q * V2 * P * u, ((hQu.mul hV1).mul hPu).mul hu,
        ((hQu.mul hV2).mul hPu).mul hu, ?_⟩
      have hsum : Q * V1 * P * u + Q * V2 * P * u = Q * (V1 + V2) * P * u := by noncomm_ring
      rw [hsum, ← hT]
      have hDW : (!![1 + W 0 0, W 0 1; 0, 1] : Matrix (Fin 2) (Fin 2) R) =
          !![1, 0; 0, 0] * W + 1 := by
        apply RomAux.mat2_ext <;>
          simp [Fin.sum_univ_two, Matrix.vecMul, dotProduct, add_comm]
      rw [hDW, ← hPEQ, hW]
      have a1 : Q * (P * (r * v) * Q * (P * v' * u' * Q) + 1) * P * u =
          (Q * P) * (r * v) * (Q * P) * v' * u' * (Q * P) * u + (Q * P) * u := by
        noncomm_ring
      rw [a1, hQP]
      simp only [one_mul, mul_one]
      have a2 : r * v * v' * u' * u = r * (v * v') * (u' * u) := by noncomm_ring
      rw [a2, hvv', hu'u, mul_one, mul_one]
  · rintro ⟨u, v, hu, hv, rfl⟩
    refine ⟨u, v, ?_, hv, rfl⟩
    obtain ⟨uu, rfl⟩ := hu
    exact ⟨↑uu⁻¹, uu⁻¹.isUnit, by rw [uu.mul_inv, one_mul]⟩
