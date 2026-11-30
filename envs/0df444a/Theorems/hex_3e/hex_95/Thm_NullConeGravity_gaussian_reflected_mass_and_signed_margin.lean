-- Prove2me | Theorems.hex_3e.hex_95.Thm_NullConeGravity_gaussian_reflected_mass_and_signed_margin
-- name    : NullConeGravity.gaussian_reflected_mass_and_signed_margin
-- status  : Proved
-- author  : @scuba8684
-- created : 2026-11-30T00:51:14.174684+00:00
-- url     : https://prove2.me/theorems/3e95f0bb-905e-58a0-a882-32f629d0e9e1
-- title:
--   Reflected Gaussian mass bounds and a positive unnormalized signed margin
-- statement:
--   A finite Gaussian product with squared transfer values between zero and q less than one has a reflected mass bounded by its fixed open weight times the exponential summability budget. A bound on the normalized product gives a sum bound and a uniform gap from one. Given the specified response and error margins, the absolute signed amplitude has a positive lower bound at the same open weight.
-- source:
--   https://arxiv.org/html/2611.34924v1#S5.E38

import Mathlib

open scoped BigOperators

theorem NullConeGravity.gaussian_reflected_mass_and_signed_margin {ι : Type*} (modes : Finset ι) (a : ι → ℝ)
    (q budget openWeight response vacuum error : ℝ)
    (aBounds : ∀ i ∈ modes, 0 ≤ a i ∧ a i ≤ q) (gap : q < 1)
    (summabilityBudget : (∑ i ∈ modes, a i) ≤ budget) (weightPositive : 0 < openWeight)
    (signedMargin : error < vacuum / 2) (responseLower : vacuum - error ≤ response) :
    let normalizedMass := ∏ i ∈ modes, (1 - a i)⁻¹
    let uncutMass := openWeight * normalizedMass
    let signedAmplitude := uncutMass * (response - vacuum / 2)
    openWeight ≤ uncutMass ∧
      uncutMass ≤ openWeight * Real.exp (budget / (1 - q)) ∧
      (∀ B : ℝ, 0 < B → normalizedMass ≤ B →
        (∑ i ∈ modes, a i) ≤ Real.log B ∧
        ∀ i ∈ modes, a i ≤ 1 - B⁻¹) ∧
      0 < openWeight * (vacuum / 2 - error) ∧
        openWeight * (vacuum / 2 - error) ≤ signedAmplitude := by
  sorry
