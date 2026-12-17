-- Prove2me | solution 1 for Young.Hybrid.norm_sepSum_le
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-17T17:10:10.970967+00:00
-- url     : https://prove2.me/submissions/111dd2bd-262e-40d1-a735-4e8b46766c98

/-
Copyright 2026 Rasmus Rahbek Østergaard and contributors. Licensed under the Apache License 2.0.
-/
import Definitions.hex_35.hex_1b.Def_Young_Hybrid_DeltaSep
import Definitions.hex_f6.hex_ea.Def_Young_Hybrid_ZSeries
import Theorems.hex_f4.hex_98.Thm_Young_Hybrid_norm_deltaLoc_inv_le
import Theorems.hex_04.hex_09.Thm_Young_Hybrid_pow_card_primeFactors_le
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















theorem norm_sum_powerset_prod_le (S : Finset ℕ) (x : ℕ → ℂ) :
    ‖∑ T ∈ S.powerset, ∏ p ∈ T, x p‖ ≤ ∏ p ∈ S, (1 + ‖x p‖) := by
  rw [prod_one_add]
  refine (norm_sum_le _ _).trans (sum_le_sum fun T _ ↦ ?_)
  rw [norm_prod]



end Young.Hybrid



open Finset
open Young
open Young.Hybrid

/-- **The separating sum is small**: `≪_ε a^ε` on `Re s ≥ ε`. -/
theorem solution {ε : ℝ} (hε : 0 < ε) :
    ∃ K : ℝ, 0 < K ∧ ∀ (c a b : ℕ), a ≠ 0 → ∀ s : ℂ, ε ≤ s.re →
      ‖∑ T ∈ (a.primeFactors ∩ b.primeFactors).powerset,
          ∏ p ∈ T, ((deltaLoc c s p)⁻¹ - 1)‖ ≤ K * (a : ℝ) ^ ε := by
  set B := 2 + 2 * (1 - (2 : ℝ) ^ (-ε))⁻¹
  have h1 := two_rpow_neg_lt_one hε
  have hB : 1 ≤ B := by
    have : 0 ≤ (1 - (2 : ℝ) ^ (-ε))⁻¹ := inv_nonneg.2 (by linarith)
    linarith
  obtain ⟨K, hK, hKb⟩ := pow_card_primeFactors_le hB hε
  refine ⟨K, hK, fun c a b ha s hs ↦ ?_⟩
  refine (norm_sum_powerset_prod_le _ _).trans ?_
  refine le_trans ?_ (hKb a ha)
  calc ∏ p ∈ a.primeFactors ∩ b.primeFactors, (1 + ‖(deltaLoc c s p)⁻¹ - 1‖)
      ≤ ∏ p ∈ a.primeFactors ∩ b.primeFactors, B := by
        refine prod_le_prod (fun _ _ ↦ by positivity) fun p hp ↦ ?_
        have hp' := Nat.prime_of_mem_primeFactors (mem_inter.1 hp).1
        have := norm_deltaLoc_inv_le hε (c := c) hp' hs
        have h2 := norm_sub_le ((deltaLoc c s p)⁻¹) 1
        rw [norm_one] at h2
        linarith
    _ = B ^ (a.primeFactors ∩ b.primeFactors).card := prod_const B
    _ ≤ B ^ a.primeFactors.card :=
        pow_le_pow_right₀ hB (card_le_card inter_subset_left)
