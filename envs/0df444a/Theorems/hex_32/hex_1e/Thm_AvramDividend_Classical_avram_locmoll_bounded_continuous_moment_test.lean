-- Prove2me | Theorems.hex_32.hex_1e.Thm_AvramDividend_Classical_avram_locmoll_bounded_continuous_moment_test
-- name    : AvramDividend.Classical.avram_locmoll_bounded_continuous_moment_test
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-27T10:23:00.173621+00:00
-- url     : https://prove2.me/theorems/321ecde5-0238-4a30-be8c-45cf8833733d
-- title:
--   Moment convergence implies convergence against bounded continuous tests including the endpoint atoms
-- statement:
--   Positive finite measures with converging moments and limit supported on [0,1] converge against bounded continuous integrable test functions. Unlike compact unit-band tests the function need not vanish at 0 or 1.
-- source:
--   Quadratic exponential transition kernel and Gaussian atom, 1db59ad0-4a3e-4a32-9e08-578b51641e84

import Mathlib
open MeasureTheory Filter Topology Set
open scoped ENNReal
noncomputable section
set_option autoImplicit false

theorem AvramDividend.Classical.avram_locmoll_bounded_continuous_moment_test
    {ι : Type*} (l : Filter ι) (μi : ι → Measure ℝ) (μ : Measure ℝ)
    (hpositive : ∀ i, ∀ᵐ z ∂μi i, 0 ≤ z)
    (hsupp : ∀ᵐ z ∂μ, z ∈ Icc (0 : ℝ) 1)
    (hpowi : ∀ i k, Integrable (fun z : ℝ => z^k) (μi i))
    (hpow : ∀ k, Integrable (fun z : ℝ => z^k) μ)
    (hmom : ∀ k, Tendsto (fun i => ∫ z : ℝ, z^k ∂μi i) l
      (𝓝 (∫ z : ℝ, z^k ∂μ)))
    (g : ℝ → ℝ) (hg : ContinuousOn g (Icc (0 : ℝ) 2))
    (M : ℝ) (hM : ∀ z, 0 ≤ z → |g z| ≤ M)
    (hgi : ∀ i, Integrable g (μi i)) (hgμ : Integrable g μ) :
    Tendsto (fun i => ∫ z, g z ∂μi i) l (𝓝 (∫ z, g z ∂μ)) := by sorry
