-- Prove2me | solution 1 for Young.Hybrid.norm_deltaLoc_inv_le
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-17T17:06:04.261063+00:00
-- url     : https://prove2.me/submissions/41fa3dc8-7384-4018-85be-926c11400013

/-
Copyright 2026 Rasmus Rahbek Østergaard and contributors. Licensed under the Apache License 2.0.
-/
import Definitions.hex_35.hex_1b.Def_Young_Hybrid_DeltaSep
import Definitions.hex_f6.hex_ea.Def_Young_Hybrid_ZSeries
import Theorems.hex_6c.hex_c7.Thm_Young_Hybrid_norm_eFac_sub_one_le
import Theorems.hex_bb.hex_2a.Thm_Young_Hybrid_two_rpow_neg_lt_one
import Mathlib

/-!
# Separating the `δ`-factor (blueprint, Prop. 5.3, shifted integral)

In the shifted integral of `S_{≤Y}` the pair `(x, y)` enters `Z_{c, kg}` through
`δ_{kg}^{(c)}(s)` with `g = x₁x₂y₁y₂`. This factor depends only on the primes of `kg`, which are
those of `a = k x₁x₂` together with those of `b = k y₁y₂`. Inclusion–exclusion on the common
primes separates it:
`δ_{kg} = δ_a δ_b Σ_{T ⊆ P(a) ∩ P(b)} ∏_{p ∈ T} (δ_p⁻¹ − 1)` (`deltaFac_sep`).
Each summand factors into an `x`-part times a `y`-part, since `T ⊆ P(a) ∩ P(b)` iff `T ⊆ P(a)`
and `T ⊆ P(b)`. This replaces the gcd parametrisation that the paper uses at this point.
-/

open Finset

namespace Young.Hybrid



















end Young.Hybrid



open Finset
open Young
open Young.Hybrid

theorem solution {ε : ℝ} (hε : 0 < ε) {c p : ℕ} (hp : p.Prime) {s : ℂ}
    (hs : ε ≤ s.re) : ‖(deltaLoc c s p)⁻¹‖ ≤ 2 * (1 - (2 : ℝ) ^ (-ε))⁻¹ := by
  have h1 := two_rpow_neg_lt_one hε
  have hB : 1 ≤ (1 - (2 : ℝ) ^ (-ε))⁻¹ := by
    rw [one_le_inv₀ (by linarith)]; linarith [show 0 < (2 : ℝ) ^ (-ε) by positivity]
  unfold deltaLoc
  split_ifs
  · rw [inv_one, norm_one]; linarith
  · have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
    have hs0 : 0 < s.re := lt_of_lt_of_le hε hs
    have hcp : ‖(p : ℂ) ^ (-s)‖ ≤ (2 : ℝ) ^ (-ε) := by
      rw [Complex.norm_natCast_cpow_of_pos hp.pos, Complex.neg_re]
      calc (p : ℝ) ^ (-s.re) ≤ (p : ℝ) ^ (-ε) :=
            Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
        _ ≤ (2 : ℝ) ^ (-ε) := Real.rpow_le_rpow_of_nonpos (by norm_num) hp2 (by linarith)
    have hlow : 1 - (2 : ℝ) ^ (-ε) ≤ ‖1 - (p : ℂ) ^ (-s)‖ := by
      have := norm_sub_norm_le (1 : ℂ) ((p : ℂ) ^ (-s))
      rw [norm_one] at this; linarith
    have he : ‖eFac p s‖ ≤ 2 := by
      have h := norm_eFac_sub_one_le hp hs
      have h2 : (p : ℝ) ^ (-1 - ε) ≤ 1 / 2 := by
        calc (p : ℝ) ^ (-1 - ε) ≤ (p : ℝ) ^ (-1 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
          _ = 1 / p := by rw [Real.rpow_neg_one, one_div]
          _ ≤ 1 / 2 := by gcongr
      have := norm_le_norm_add_norm_sub' (eFac p s) 1
      rw [norm_one] at this
      linarith
    rw [mul_inv, inv_inv, norm_mul, norm_inv, mul_comm]
    exact mul_le_mul he (inv_anti₀ (by linarith) hlow) (by positivity) (by norm_num)
