-- Prove2me | solution 1 for FourBlockIP.Lemma6.phase_ball
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T21:34:05.512722+00:00
-- url     : https://prove2.me/submissions/50594ab0-18ff-4170-b36b-81fa11cd536e

import Mathlib

theorem solution {p ℓ : ℕ} (M : ℕ) (hM : 1 ≤ M) (V : Matrix (Fin ℓ) (Fin p) ℝ) (w : Fin ℓ → ℝ)
    (c : Fin p → ℝ) (ρ : ℝ)
    (hball : ∀ y : Fin p → ℝ, (∀ i, ∑ j, V i j * y j ≤ w i) → ∀ j, |y j - c j| ≤ ρ) :
    (∀ y : Fin p → ℤ, ∃ rh v : Fin p → ℤ, (∀ j, 0 ≤ rh j ∧ rh j < M) ∧ ∀ j, y j = rh j + M * v j) ∧
    ∀ (rh v : Fin p → ℤ), (∀ i, ∑ j, V i j * ((rh j : ℝ) + M * v j) ≤ w i) →
      ∀ j, |(v j : ℝ) - (c j - rh j) / M| ≤ ρ / M := by
  have hM0 : (0 : ℤ) < M := by exact_mod_cast hM
  refine ⟨fun y => ⟨fun j => y j % M, fun j => y j / M, fun j =>
    ⟨Int.emod_nonneg _ hM0.ne', Int.emod_lt_of_pos _ hM0⟩, fun j => by rw [mul_comm]; exact (Int.emod_add_ediv_mul _ _).symm⟩,
    fun rh v hv j => ?_⟩
  have hMr : (0 : ℝ) < M := by exact_mod_cast hM
  have h := hball (fun j => (rh j : ℝ) + M * v j) hv j
  have : (v j : ℝ) - (c j - rh j) / M = ((rh j : ℝ) + M * v j - c j) / M := by
    field_simp; ring
  rw [this, abs_div, abs_of_pos hMr]
  exact div_le_div_of_nonneg_right h hMr.le
