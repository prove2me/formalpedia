-- Prove2me | Theorems.hex_21.hex_d6.Thm_NullConeDirectUncut_finite_gaussian_product_mass_bounds
-- name    : NullConeDirectUncut.finite_gaussian_product_mass_bounds
-- status  : Proved
-- author  : @scuba8684
-- created : 2026-11-29T20:10:46.381778+00:00
-- url     : https://prove2.me/theorems/21d6a8c3-16d1-544d-bc78-50b93f9bab02
-- title:
--   Finite Gaussian inverse-determinant mass bounds
-- statement:
--   Let a be a finite family of nonnegative squared Gaussian transfer values bounded by q < 1, and let the normalized mass be the product of the inverses of 1 - a. Its log bounds the sum of the values below, and its mass is bounded above by the exponential of that sum divided by 1 - q. Any positive upper mass bound B also forces the sum to be at most log B and each value to be at most 1 - 1/B. The statement concerns the finite product and its cutoff bounds.
-- source:
--   https://arxiv.org/html/2611.34924v1#A4.E8

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Tactic

open scoped BigOperators

theorem NullConeDirectUncut.finite_gaussian_product_mass_bounds {ι : Type*} (modes : Finset ι) (a : ι → ℝ) {q : ℝ}
    (ha : ∀ i ∈ modes, 0 ≤ a i ∧ a i ≤ q) (hq : q < 1) :
    let mass := ∏ i ∈ modes, (1 - a i)⁻¹
    (∑ i ∈ modes, a i) ≤ Real.log mass ∧
      mass ≤ Real.exp ((∑ i ∈ modes, a i) / (1 - q)) ∧
      ∀ B : ℝ, 0 < B → mass ≤ B →
        (∑ i ∈ modes, a i) ≤ Real.log B ∧ ∀ i ∈ modes, a i ≤ 1 - B⁻¹ := by
  sorry
