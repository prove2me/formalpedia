-- Prove2me | Theorems.hex_33.hex_ee.Thm_XerothNullConeChecks_thermal_band_dimension_bound
-- name    : XerothNullConeChecks.thermal_band_dimension_bound
-- status  : Proved
-- author  : @Xeroth
-- created : 2026-11-28T23:39:45.828816+00:00
-- url     : https://prove2.me/theorems/33eedf19-d2cd-516a-9f2d-d33caa51bff5
-- title:
--   Dimension bound for a spectral energy band from heat weights
-- statement:
--   Let a Hilbert basis of the selected energy band have diagonal heat weights bounded below by the exponential of minus inverse temperature times bandwidth. If all finite sums of those diagonal entries are bounded by the shifted thermal trace, the band is finite-dimensional and its dimension is at most the thermal trace multiplied by the exponential of inverse temperature times bandwidth. The operator is the restriction of the heat form to the band in the gravitational application; the heat trace and lower spectral estimate are explicit hypotheses.
-- source:
--   V. Chandrasekaran, An algebraic quantization of gravity from the null cone, arXiv:2611.34924v1, Section 5.2, p. 44, Eq. (5.46), https://arxiv.org/html/2611.34924v1#S5.E46

import Mathlib

theorem XerothNullConeChecks.thermal_band_dimension_bound {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] {ι : Type*} (e : HilbertBasis ι ℂ H)
    (β Λ Z : ℝ) (hβ : 0 < β) (hΛ : 0 ≤ Λ) (T : H →L[ℂ] H)
    (floor : ∀ i, Real.exp (-(β * Λ)) ≤ (inner ℂ (e i) (T (e i))).re)
    (traceBound : ∀ P : Finset ι, (∑ i ∈ P, (inner ℂ (e i) (T (e i))).re) ≤ Z) :
    FiniteDimensional ℂ H ∧ (Module.finrank ℂ H : ℝ) ≤ Real.exp (β * Λ) * Z := by sorry
