-- Prove2me | solution 1 for CardinCollinsNagatsu2026.alpha_uniform
-- status  : ACCEPTED   (prove)
-- author  : @Songyang Zhang
-- created : 2026-12-11T03:35:12.382197+00:00
-- url     : https://prove2.me/submissions/a45f79ac-36d3-4fd5-87c7-095163f2f45a

import Definitions.hex_fc.hex_c4.Def_CardinCollinsNagatsu2026_Defs
import Mathlib

namespace CardinCollinsNagatsu2026.Thm0

open CardinCollinsNagatsu2026 Finset

theorem alpha_uniform' {N : ℕ} (hN : 4 ≤ N) (ℓ : ℕ) (hℓ : 2 ≤ ℓ) :
    0 < 1 / ((N : ℝ) ^ (ℓ - 1) * alphaCoef N ℓ) ∧
    1 / ((N : ℝ) ^ (ℓ - 1) * alphaCoef N ℓ) = (N : ℝ) / (((N : ℝ) - 1) ^ ℓ - (-1) ^ ℓ) ∧
    (N : ℝ) / (((N : ℝ) - 1) ^ ℓ - (-1) ^ ℓ) ≤ 1 / ((N : ℝ) - 2) := by
  have hN' : (4 : ℝ) ≤ N := by exact_mod_cast hN
  have hNpos : (0 : ℝ) < N := by linarith
  have hD : (N : ℝ) * ((N : ℝ) - 2) ≤ ((N : ℝ) - 1) ^ ℓ - (-1) ^ ℓ := by
    have h1 : ((N : ℝ) - 1) ^ 2 ≤ ((N : ℝ) - 1) ^ ℓ := pow_le_pow_right₀ (by linarith) hℓ
    have h2 : (-1 : ℝ) ^ ℓ ≤ 1 := by
      rcases neg_one_pow_eq_or ℝ ℓ with h | h <;> rw [h] <;> norm_num
    nlinarith
  have hDpos : 0 < ((N : ℝ) - 1) ^ ℓ - (-1) ^ ℓ := by nlinarith
  have key : (N : ℝ) ^ (ℓ - 1) * alphaCoef N ℓ = (((N : ℝ) - 1) ^ ℓ - (-1) ^ ℓ) / N := by
    unfold alphaCoef
    obtain ⟨m, rfl⟩ : ∃ m, ℓ = m + 1 := ⟨ℓ - 1, by omega⟩
    simp only [Nat.add_sub_cancel]
    have e1 : (1 - 1 / (N : ℝ)) = ((N : ℝ) - 1) / N := by field_simp
    rw [e1, div_pow, div_pow]
    field_simp
    ring
  have eq2 : 1 / ((N : ℝ) ^ (ℓ - 1) * alphaCoef N ℓ) =
      (N : ℝ) / (((N : ℝ) - 1) ^ ℓ - (-1) ^ ℓ) := by
    rw [key, one_div_div]
  refine ⟨?_, eq2, ?_⟩
  · rw [eq2]; exact div_pos hNpos hDpos
  · rw [div_le_div_iff₀ hDpos (by linarith)]
    linarith

end CardinCollinsNagatsu2026.Thm0

open CardinCollinsNagatsu2026
open Finset

theorem solution {N : ℕ} (hN : 4 ≤ N) (ℓ : ℕ) (hℓ : 2 ≤ ℓ) :
    0 < 1 / ((N : ℝ) ^ (ℓ - 1) * alphaCoef N ℓ) ∧
    1 / ((N : ℝ) ^ (ℓ - 1) * alphaCoef N ℓ) = (N : ℝ) / (((N : ℝ) - 1) ^ ℓ - (-1) ^ ℓ) ∧
    (N : ℝ) / (((N : ℝ) - 1) ^ ℓ - (-1) ^ ℓ) ≤ 1 / ((N : ℝ) - 2) :=
  Thm0.alpha_uniform' hN ℓ hℓ
