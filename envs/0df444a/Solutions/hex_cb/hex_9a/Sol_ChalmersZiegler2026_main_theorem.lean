-- Prove2me | solution 1 for ChalmersZiegler2026.main_theorem
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @ichxorya
-- created : 2026-12-16T11:44:58.535082+00:00
-- url     : https://prove2.me/submissions/160b2c5e-8389-46f9-9d46-c0aef684b48c
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Definitions.hex_9e.hex_db.Def_ChalmersZiegler2026_Defs
import Theorems.hex_f4.hex_6d.Thm_ChalmersZiegler2026_construction
import Theorems.hex_47.hex_da.Thm_ChalmersZiegler2026_equalisation
import Theorems.hex_7e.hex_62.Thm_ChalmersZiegler2026_count_from_ratio
import Mathlib

open ChalmersZiegler2026

theorem solution : ∀ r : ℕ, ∃ d : ℕ, 0 < d ∧ ∃ A : Finset (Fin d → ℝ),
    A.card = r * d + 1 ∧ IsL1Equilateral A := by
  intro r
  rcases Nat.eq_zero_or_pos r with rfl | hr
  · refine ⟨1, one_pos, {0}, by simp, ?_⟩
    intro x hx y hy hxy
    simp only [Finset.mem_singleton] at hx hy
    exact absurd (hx.trans hy.symm) hxy
  obtain ⟨n, d₀, C, hC, hd₀, hN, f₀, e, he0, hdiv, hf, hSb⟩ := construction r hr
  set S : ℕ := ∑ b, e b with hSdef
  have hSpos : 0 < S := by
    have : 0 < 4 * r * C * d₀ := by positivity
    omega
  -- choose a power of two `R ≥ max (2^n, 4 r S)`
  set t : ℕ := n + 4 * r * S with ht
  set R : ℕ := 2 ^ t with hRdef
  have hRN : 2 ^ n ≤ R := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hR4 : 4 * r * S ≤ R := by
    have h1 : 4 * r * S < 2 ^ (4 * r * S) := Nat.lt_two_pow_self
    have h2 : 2 ^ (4 * r * S) ≤ 2 ^ t := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  have hRS : S ≤ R := by
    have : S ≤ 4 * r * S := Nat.le_mul_of_pos_left S (by positivity)
    omega
  obtain ⟨d, hd, A, hcard, hA, hratio⟩ :=
    equalisation n d₀ C hC f₀ e he0 hdiv hf hSpos R ⟨t, rfl⟩ hRN hRS
  have hcardpos : 0 < A.card := by rw [hcard]; positivity
  have key : (r : ℝ) * d < A.card := by
    refine count_from_ratio r hr (d : ℝ) (A.card : ℝ) (2 ^ n : ℝ) (S : ℝ) (R : ℝ) (C : ℝ) (d₀ : ℝ)
      (by exact_mod_cast hcardpos) (by exact_mod_cast hSpos) ?_ ?_ ?_ ?_
    · exact_mod_cast hN
    · exact_mod_cast hSb
    · exact_mod_cast hR4
    · simpa [hSdef] using hratio
  have key' : r * d < A.card := by exact_mod_cast key
  obtain ⟨B, hBA, hBcard⟩ := Finset.exists_subset_card_eq (s := A) (n := r * d + 1) (by omega)
  refine ⟨d, hd, B, hBcard, ?_⟩
  intro x hx y hy hxy
  exact hA x (hBA hx) y (hBA hy) hxy
