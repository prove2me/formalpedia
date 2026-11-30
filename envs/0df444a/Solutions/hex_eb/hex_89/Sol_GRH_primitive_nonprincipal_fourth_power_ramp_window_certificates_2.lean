-- Prove2me | solution 2 for GRH.primitive_nonprincipal_fourth_power_ramp_window_certificates
-- status  : ACCEPTED   (prove)
-- author  : @scuba8684
-- created : 2026-11-28T02:14:16.546002+00:00
-- url     : https://prove2.me/submissions/f2d7bb05-310d-4486-a490-b8085e56396c

import Theorems.hex_92.hex_2c.Thm_GRH_prime_only_corrected_ramp_sqrt_error
import Theorems.hex_ba.hex_6d.Thm_GRH_primitive_nonprincipal_prime_only_fourth_power_ramp_windows
import Mathlib

open Finset ArithmeticFunction

theorem solution :
    ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q), χ.IsPrimitive → χ ≠ 1 →
      ∀ θ : ℝ, 1/2 < θ → θ ≤ (0.8749570698:ℝ) → ∃ δ C : ℝ, 0 < δ ∧ 0 ≤ C ∧
        ∀ K₀ : ℕ, ∃ K : ℕ, K₀ ≤ K ∧ 1 ≤ K ∧
          ∀ j : ℕ, K ≤ j → (j-1)^4 ≤ ⌊((K^4 : ℕ):ℝ)^(1+δ)⌋₊+1 →
          let k := j^4
          (∑ n ∈ range (k+1), vonMangoldt n * (χ (n:ZMod q)).re *
            max ((k:ℝ)/(n:ℝ)-1) 0) +
            (k:ℝ) * (deriv χ.LFunction 1 / χ.LFunction 1).re ≤ C*(k:ℝ)^θ := by
  obtain ⟨E, hE, hcompare⟩ := GRH.prime_only_corrected_ramp_sqrt_error
  intro q _ χ hp hn θ hθ hmax
  obtain ⟨δ, C, hδ, hC, hwindow⟩ :=
    GRH.primitive_nonprincipal_prime_only_fourth_power_ramp_windows q χ hp hn θ hθ hmax
  refine ⟨δ, C + E, hδ, add_nonneg hC hE, ?_⟩
  intro K₀
  obtain ⟨K,hK₀,hK,hvalues⟩ := hwindow K₀
  refine ⟨K, hK₀, hK, ?_⟩
  intro j hj hlast
  let k := j^4
  have hk : 1 ≤ k := Nat.one_le_pow _ _ (by omega)
  have hb (n : ℕ) : |(χ (n:ZMod q)).re| ≤ 1 := (Complex.abs_re_le_norm _).trans (χ.norm_le_one _)
  have herr := (hcompare (fun n : ℕ => (χ (n:ZMod q)).re) hb).2 k hk
    (deriv χ.LFunction 1 / χ.LFunction 1).re
  have hprime := hvalues j hj hlast
  have heq : (∑ n ∈ range (k+1) with n.Prime, vonMangoldt n * (χ (n:ZMod q)).re *
      max ((k:ℝ)/n-1) 0) = ∑ n ∈ range (k+1) with n.Prime, Real.log n *
        (χ (n:ZMod q)).re * max ((k:ℝ)/n-1) 0 := by
    apply sum_congr rfl; intro n hmem
    rw [vonMangoldt_apply_prime (mem_filter.mp hmem).2]
  rw [heq] at herr
  have hpow : Real.sqrt (k:ℝ) ≤ (k:ℝ)^θ := by
    rw [Real.sqrt_eq_rpow]
    exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hk) hθ.le
  dsimp only at hprime ⊢
  change _ ≤ (C+E)*(k:ℝ)^θ
  linarith only [(abs_le.mp herr).2, hprime, mul_le_mul_of_nonneg_left hpow hE]
