-- Prove2me | solution 1 for Suzuki2026.hamming_vs_id
-- status  : ACCEPTED   (prove)
-- author  : @Songyang Zhang
-- created : 2026-12-11T03:10:47.159168+00:00
-- url     : https://prove2.me/submissions/91c83fe2-80d6-429b-9176-c1ecc9a659af

import Definitions.hex_bb.hex_21.Def_Suzuki2026_Defs
import Mathlib

open Matrix

open Suzuki2026

theorem solution {n : ℕ} (Tm : Bits n → Bits n → ℝ) (hnn : ∀ x z, 0 ≤ Tm x z)
    (hrow : ∀ x, ∑ z, Tm x z = 1) :
    1 - ((2 : ℝ) ^ n)⁻¹ * ∑ x, Tm x x +
        ((2 : ℝ) ^ n)⁻¹ * ∑ x, ∑ z, (if 2 ≤ hamming x z then Tm x z else 0) ≤
      ((2 : ℝ) ^ n)⁻¹ * ∑ x, ∑ z, (hamming x z : ℝ) * Tm x z := by
  have hcard : (Fintype.card (Bits n) : ℝ) = 2 ^ n := by simp [Bits]
  have hpos : (0:ℝ) < 2 ^ n := by positivity
  have hone : (1:ℝ) = ((2 : ℝ) ^ n)⁻¹ * ∑ x : Bits n, ∑ z : Bits n, Tm x z := by
    simp_rw [hrow]
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
    rw [hcard]
    field_simp
  have hkey : ∀ x : Bits n,
      ∑ z, Tm x z - Tm x x + ∑ z, (if 2 ≤ hamming x z then Tm x z else 0) ≤
        ∑ z, (hamming x z : ℝ) * Tm x z := by
    intro x
    have hxx : Tm x x = ∑ z, (if z = x then Tm x z else 0) := by simp
    rw [hxx, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro z _
    by_cases hz : z = x
    · subst hz
      have h0 : hamming z z = 0 := by simp [hamming]
      simp [h0]
    · have h1 : 1 ≤ hamming x z := by
        rw [Nat.one_le_iff_ne_zero]
        intro h0
        apply hz
        unfold hamming at h0
        rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff] at h0
        funext i
        have := h0 (Finset.mem_univ i)
        exact (not_not.mp this).symm
      rw [if_neg hz, sub_zero]
      by_cases h2 : 2 ≤ hamming x z
      · rw [if_pos h2]
        have h2' : (2:ℝ) ≤ (hamming x z : ℝ) := by exact_mod_cast h2
        nlinarith [hnn x z]
      · rw [if_neg h2, add_zero]
        have h1' : (1:ℝ) ≤ (hamming x z : ℝ) := by exact_mod_cast h1
        nlinarith [hnn x z]
  have hmain : ((2 : ℝ) ^ n)⁻¹ * ∑ x, (∑ z, Tm x z - Tm x x +
        ∑ z, (if 2 ≤ hamming x z then Tm x z else 0)) ≤
      ((2 : ℝ) ^ n)⁻¹ * ∑ x, ∑ z, (hamming x z : ℝ) * Tm x z :=
    mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun x _ => hkey x)) (by positivity)
  calc 1 - ((2 : ℝ) ^ n)⁻¹ * ∑ x, Tm x x +
        ((2 : ℝ) ^ n)⁻¹ * ∑ x, ∑ z, (if 2 ≤ hamming x z then Tm x z else 0)
      = ((2 : ℝ) ^ n)⁻¹ * ∑ x, (∑ z, Tm x z - Tm x x +
        ∑ z, (if 2 ≤ hamming x z then Tm x z else 0)) := by
        rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, mul_add, mul_sub, ← hone]
    _ ≤ _ := hmain
