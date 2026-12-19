-- Prove2me | solution 1 for ProperEqExtensive.Sec4.lemma_4_6_outside_valid
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T19:28:38.796323+00:00
-- url     : https://prove2.me/submissions/c76922fc-d40b-486c-8b5e-a38d6a35d860

import Mathlib

namespace ProperEqExtensive.Sec4

theorem lemma_4_6_outside_valid' (N d k : ℕ) (hN : 1 ≤ N) (hd : 1 ≤ d) (ε : ℝ) (hε0 : 0 < ε)
    (hε1 : ε ≤ 1) (x lσ : ℝ) (hx : 0 < x) (hxl : x ≤ N * lσ) :
    0 < x / (4 * (N : ℝ) ^ 2 * d) * ε ^ k ∧
      x / (4 * (N : ℝ) ^ 2 * d) * ε ^ k ≤ lσ / (2 * N * d) := by
  have hN' : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hd' : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hpos : (0 : ℝ) < 4 * (N : ℝ) ^ 2 * d := by positivity
  have hek : ε ^ k ≤ 1 := pow_le_one₀ hε0.le hε1
  have hek0 : 0 < ε ^ k := pow_pos hε0 k
  have hq : 0 < x / (4 * (N : ℝ) ^ 2 * d) := div_pos hx hpos
  refine ⟨mul_pos hq hek0, ?_⟩
  calc x / (4 * (N : ℝ) ^ 2 * d) * ε ^ k ≤ x / (4 * (N : ℝ) ^ 2 * d) * 1 :=
        mul_le_mul_of_nonneg_left hek hq.le
    _ ≤ (N * lσ) / (4 * (N : ℝ) ^ 2 * d) := by
        rw [mul_one]; exact div_le_div_of_nonneg_right hxl hpos.le
    _ = lσ / (2 * N * d) / 2 := by field_simp; ring
    _ ≤ lσ / (2 * N * d) := by
        have : 0 ≤ lσ := by nlinarith
        have : 0 ≤ lσ / (2 * N * d) := by positivity
        linarith

end ProperEqExtensive.Sec4

theorem solution (N d k : ℕ) (hN : 1 ≤ N) (hd : 1 ≤ d) (ε : ℝ) (hε0 : 0 < ε)
    (hε1 : ε ≤ 1) (x lσ : ℝ) (hx : 0 < x) (hxl : x ≤ N * lσ) :
    0 < x / (4 * (N : ℝ) ^ 2 * d) * ε ^ k ∧
      x / (4 * (N : ℝ) ^ 2 * d) * ε ^ k ≤ lσ / (2 * N * d) :=
  ProperEqExtensive.Sec4.lemma_4_6_outside_valid' N d k hN hd ε hε0 hε1 x lσ hx hxl
