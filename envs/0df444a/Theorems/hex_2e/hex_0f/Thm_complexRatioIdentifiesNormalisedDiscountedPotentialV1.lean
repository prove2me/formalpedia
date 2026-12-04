-- Prove2me | Theorems.hex_2e.hex_0f.Thm_complexRatioIdentifiesNormalisedDiscountedPotentialV1
-- name    : complexRatioIdentifiesNormalisedDiscountedPotentialV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-03T14:47:23.368236+00:00
-- url     : https://prove2.me/theorems/2e0f5c1a-c003-5a65-aef9-7edf49d7446b
-- title:
--   Complex Laplace ratios identify the normalized discounted ladder potential
-- statement:
--   A finite nonnegative time-height law with the Wiener–Hopf ratio transforms equals the exponentially discounted ladder potential scaled by its positive time exponent.
-- source:
--   Kyprianou Chapter 7, Theorem 7.7, normalized ladder potentials

import Mathlib
import Theorems.hex_bf.hex_89.Thm_ratioLaplaceLawEqualsNormalisedDiscountedBivariatePotentialV1
open MeasureTheory Set Filter
open scoped ENNReal
set_option autoImplicit false

theorem complexRatioIdentifiesNormalisedDiscountedPotentialV1
    (mu U : Measure (ℝ × ℝ)) [IsFiniteMeasure mu]
    (hmu : ∀ᵐ z ∂mu, 0 ≤ z.1 ∧ 0 ≤ z.2)
    (q : ℝ) (hq : 0 < q)
    (kappa : ℂ → ℂ → ℂ)
    (hReal : ∀ a b : ℝ, 0 ≤ a → 0 ≤ b →
      let k := kappa (↑a : ℂ) (↑b : ℂ)
      k = (↑k.re : ℂ) ∧ 0 ≤ k.re)
    (hNZ : ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → kappa (↑(q+a) : ℂ) (↑b : ℂ) ≠ 0)
    (hU : ∀ a b : ℝ, 0 < a → 0 ≤ b →
      (∫⁻ z, ENNReal.ofReal (Real.exp (-a*z.1-b*z.2)) ∂U) =
        (ENNReal.ofReal (kappa (↑a : ℂ) (↑b : ℂ)).re)⁻¹)
    (hRatio : ∀ a b : ℝ, 0 < a → 0 < b →
      (∫ z, Complex.exp (-(↑a : ℂ)*(↑z.1 : ℂ)-(↑b : ℂ)*(↑z.2 : ℂ)) ∂mu) =
        kappa (↑q : ℂ) 0 / kappa (↑(q+a) : ℂ) (↑b : ℂ)) :
    mu = ENNReal.ofReal (kappa (↑q : ℂ) 0).re •
      U.withDensity (fun z => ENNReal.ofReal (Real.exp (-q*z.1))) := by sorry
