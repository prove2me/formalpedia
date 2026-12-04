-- Prove2me | Theorems.hex_1a.hex_d0.Thm_cramerLadderRootFromCriticalPotentialMomentV1
-- name    : cramerLadderRootFromCriticalPotentialMomentV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-03T16:35:07.808559+00:00
-- url     : https://prove2.me/theorems/1ad0f867-62b7-5e93-b122-b20947cf7359
-- title:
--   The ladder exponent vanishes at the critical potential moment
-- statement:
--   Finite subcritical exponential moments and an infinite critical moment for the actual ladder potential force the ladder exponent to vanish exactly at the boundary, by Fubini and Fatou.
-- source:
--   Kyprianou Chapter 7 Theorem 7.6

import Mathlib.MeasureTheory.Measure.Haar.OfBasis
open MeasureTheory Set Filter
open scoped ENNReal Topology
set_option autoImplicit false

theorem cramerLadderRootFromCriticalPotentialMomentV1
    (K : ℝ → Measure ℝ) (hK : Measurable K)
    (U : Measure ℝ)
    (hU : ∀ B : Set ℝ, MeasurableSet B →
      U B = ∫⁻ t in Ici (0:ℝ), K t B ∂volume)
    (κ : ℝ → ℝ) (a : ℝ)
    (hFinite : ∀ h : ℝ, 0 < h →
      (∫⁻ y, ENNReal.ofReal (Real.exp (-(a+h)*y)) ∂U) ≠ ⊤)
    (hInfinite : (∫⁻ y, ENNReal.ofReal (Real.exp (-a*y)) ∂U) = ⊤)
    (hKernel : ∀ t : ℝ, 0 ≤ t → ∀ θ : ℝ, a ≤ θ →
      (∫⁻ y, ENNReal.ofReal (Real.exp (-θ*y)) ∂K t) =
        ENNReal.ofReal (Real.exp (-t*κ θ))) :
    κ a = 0 ∧ ∀ h : ℝ, 0 < h → 0 < κ (a+h) := by sorry
