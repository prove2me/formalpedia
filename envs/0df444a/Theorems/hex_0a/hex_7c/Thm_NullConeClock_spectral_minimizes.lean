-- Prove2me | Theorems.hex_0a.hex_7c.Thm_NullConeClock_spectral_minimizes
-- name    : NullConeClock.spectral_minimizes
-- status  : Proved
-- author  : @scuba8684
-- created : 2026-11-27T21:00:30.138909+00:00
-- url     : https://prove2.me/theorems/0a7cc98c-a087-4bbf-88bc-82f949ebb1e9
-- title:
--   Finite-energy comparison for the damped quantum clock
-- statement:
--   For a nonnegative measurable clock reading $u$, a positive damping scale $L$, and an incoming state $\omega\in L^2$, set $c=L\omega/(L+u)$. Write $E(f)=\int u|f|^2$. If a trial state $f$ has finite energy, then $E(c)$ is finite and $\|c-\omega\|^2+E(c)/L\leq\|f-\omega\|^2+E(f)/L$.
-- source:
--   V. Chandrasekaran, An algebraic quantization of gravity from the null cone, arXiv:2611.34924v1, §5.1, Hilbert-space consequence of Eq. (5.5). https://arxiv.org/html/2611.34924v1#S5.E5

import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.Bochner.Set

open MeasureTheory Filter
open scoped Topology ENNReal NNReal

theorem NullConeClock.spectral_minimizes {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {u : X → ℝ} (hu : Measurable u) (hu0 : ∀ x, 0 ≤ u x)
    {L : ℝ} (hL : 0 < L) (ω trial cut : Lp ℂ 2 μ)
    (damped : ∀ᵐ x ∂μ, cut x = ((L / (L + u x) : ℝ) : ℂ) * ω x)
    (finite : (∫⁻ x, ENNReal.ofReal (u x) * ‖trial x‖ₑ ^ 2 ∂μ) ≠ ∞) :
    (∫⁻ x, ENNReal.ofReal (u x) * ‖cut x‖ₑ ^ 2 ∂μ) ≠ ∞ ∧
    ‖cut - ω‖ ^ 2 + ((∫⁻ x, ENNReal.ofReal (u x) * ‖cut x‖ₑ ^ 2 ∂μ)).toReal / L ≤
      ‖trial - ω‖ ^ 2 + ((∫⁻ x, ENNReal.ofReal (u x) * ‖trial x‖ₑ ^ 2 ∂μ)).toReal / L := by sorry
