-- Prove2me | Theorems.hex_42.hex_5a.Thm_PvsNP_bounded_affine_endpoint_clock_interpolation
-- name    : PvsNP.bounded_affine_endpoint_clock_interpolation
-- status  : Proved
-- author  : @Jie Luo
-- created : 2026-12-06T02:34:34.990834+00:00
-- url     : https://prove2.me/theorems/425ab9cf-3caa-5a8a-9166-846675a2778d
-- title:
--   Two bounded samples normalize both an affine endpoint and an affine clock
-- statement:
--   On an integer domain in [0,U], suppose an integer endpoint and elapsed clock are affine over the rationals, with respective ranges in [0,U] and [0,T]. Any two distinct domain points recover both functions by the affine interpolation formula with a common positive denominator at most U. The endpoint and clock slope numerators have absolute values at most U and T respectively.
--
--   Interpolation by bounded data can replace large intermediate affine coefficients during grammar-compressed exact replay.
-- source:
--   Exact bounded composition of residue-affine axis returns, section Keep coefficients small after every merge, recorded-diagonal-bounded-affine-slp.md. Application: https://prove2.me/theorems/0361eb3e-aff7-5cd4-9538-104202d26975

import Mathlib

set_option autoImplicit false

theorem PvsNP.bounded_affine_endpoint_clock_interpolation (domain : Set ℤ) (endpoint duration : ℤ → ℤ) (positionCap timeCap x₀ x₁ : ℤ)
    (endpointAffine : ∃ a b : ℚ, ∀ x ∈ domain, (endpoint x : ℚ) = a * (x : ℚ) + b)
    (durationAffine : ∃ a b : ℚ, ∀ x ∈ domain, (duration x : ℚ) = a * (x : ℚ) + b)
    (inside : ∀ x ∈ domain, 0 ≤ x ∧ x ≤ positionCap)
    (endpointBounds : ∀ x ∈ domain, 0 ≤ endpoint x ∧ endpoint x ≤ positionCap)
    (timeBounds : ∀ x ∈ domain, 0 ≤ duration x ∧ duration x ≤ timeCap)
    (first : x₀ ∈ domain) (second : x₁ ∈ domain) (ordered : x₀ < x₁) :
    let stride := x₁ - x₀
    let endpointDiff := endpoint x₁ - endpoint x₀
    let timeDiff := duration x₁ - duration x₀
    0 < stride ∧ stride ≤ positionCap ∧ |endpointDiff| ≤ positionCap ∧ |timeDiff| ≤ timeCap ∧
      ∀ x ∈ domain,
        (endpoint x₀ : ℚ) + ((endpointDiff : ℚ) / (stride : ℚ)) * ((x : ℚ) - (x₀ : ℚ)) =
          (endpoint x : ℚ) ∧
        (duration x₀ : ℚ) + ((timeDiff : ℚ) / (stride : ℚ)) * ((x : ℚ) - (x₀ : ℚ)) =
          (duration x : ℚ) := by sorry
