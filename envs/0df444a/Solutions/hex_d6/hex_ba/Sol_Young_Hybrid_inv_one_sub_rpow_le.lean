-- Prove2me | solution 1 for Young.Hybrid.inv_one_sub_rpow_le
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-15T18:42:31.739232+00:00
-- url     : https://prove2.me/submissions/a42e8249-be18-4ee4-b38d-0ee4eaede390

/-
Copyright 2026 Rasmus Rahbek Østergaard and contributors. Licensed under the Apache License 2.0.
-/
import Definitions.hex_c9.hex_de.Def_Young_Hybrid_SmoothCount
import Mathlib

/-!
# Counting smooth numbers: `#{n ≤ X : n ∣ m^∞} ≪_ε (Xm)^ε`

`card_smooth_le_rpow`: for every `ε > 0` there is `C` with
`#{1 ≤ n ≤ X : every prime factor of n divides m} ≤ C X^ε m^ε`.

This is Rankin's trick: the count is at most `∑ (X/n)^ε ≤ X^ε ∏_{p ∣ m} (1 - p^{-ε})⁻¹`
(Mathlib's Euler product over `factoredNumbers`), and a local factor is at most `p^ε` when
`p^ε ≥ 2` and at most `(1 - 2^{-ε})⁻¹ p^ε` otherwise; there are at most `2^{1/ε} + 1` primes of
the second kind.

In the blueprint this bounds the multiplicity of the gcd parametrization (the paper's (5.18)
holds with a factor `N^ε`) and the number of `r₀ ∣ (kg₁g₂)^∞` and `r_g ∣ (g₁g₂)^∞`.
-/

open Finset Real

namespace Young.Hybrid













end Young.Hybrid



open Finset Real
open Young
open Young.Hybrid

/-- The local factor: `(1 - p^{-ε})⁻¹ ≤ c_p p^ε` with `c_p = 1` when `p^ε ≥ 2`. -/
theorem solution {ε : ℝ} (hε : 0 < ε) {p : ℕ} (hp : p.Prime) :
    (1 - (p : ℝ) ^ (-ε))⁻¹ ≤
      (if (2 : ℝ) ≤ (p : ℝ) ^ ε then 1 else (1 - (2 : ℝ) ^ (-ε))⁻¹) * (p : ℝ) ^ ε := by
  have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
  have hp0 : (0 : ℝ) < p := by linarith
  have hpe : (1 : ℝ) ≤ (p : ℝ) ^ ε := one_le_rpow (by linarith) hε.le
  have hneg : (p : ℝ) ^ (-ε) = ((p : ℝ) ^ ε)⁻¹ := rpow_neg hp0.le ε
  have h2lt : (2 : ℝ) ^ (-ε) < 1 := rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  split_ifs with h
  · rw [one_mul, hneg]
    have hq : 0 < (p : ℝ) ^ ε := by positivity
    have h1 : ((p : ℝ) ^ ε)⁻¹ ≤ 1 / 2 := by
      rw [inv_eq_one_div]; exact div_le_div_of_nonneg_left (by norm_num) (by norm_num) h
    have h3 : 0 < 1 - ((p : ℝ) ^ ε)⁻¹ := by linarith
    rw [inv_le_iff_one_le_mul₀' h3]
    have : (1 - ((p : ℝ) ^ ε)⁻¹) * (p : ℝ) ^ ε = (p : ℝ) ^ ε - 1 := by
      field_simp
    rw [this]; linarith
  · have h3 : 0 < 1 - (2 : ℝ) ^ (-ε) := by linarith
    have hle : (p : ℝ) ^ (-ε) ≤ (2 : ℝ) ^ (-ε) :=
      rpow_le_rpow_of_nonpos (by norm_num) hp2 (by linarith)
    have h4 : 0 < 1 - (p : ℝ) ^ (-ε) := by linarith
    calc (1 - (p : ℝ) ^ (-ε))⁻¹ ≤ (1 - (2 : ℝ) ^ (-ε))⁻¹ :=
          inv_anti₀ h3 (by linarith)
      _ ≤ (1 - (2 : ℝ) ^ (-ε))⁻¹ * (p : ℝ) ^ ε :=
          le_mul_of_one_le_right (by positivity) hpe
