-- Prove2me | Theorems.hex_02.hex_e1.Thm_RieszMF_Global_gronwall_lintegral
-- name    : RieszMF.Global.gronwall_lintegral
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-01T16:24:00.955205+00:00
-- url     : https://prove2.me/theorems/02e1bc5c-89fd-5241-9794-5a275e39a137
-- title:
--   Gronwall–Bellman lemma: $\varphi\le\alpha+\int_0^t c\varphi\Rightarrow\varphi\le\alpha e^{\int_0^t c}$
-- statement:
--   This is the Gronwall–Bellman lemma in integral form, the step that turns the integral inequality (7.11) for the expected modulated energy into the exponential bound (7.12).
--
--   Let $T\in\mathbb R$, let $c:\mathbb R\to[0,\infty)$ be continuous, let $\alpha\in[0,\infty]$, and let $\varphi:\mathbb R\to[0,\infty]$ be a function which is bounded on $[0,T]$ by a finite constant $B$. Suppose that
--   $$\varphi(t)\le\alpha+\int_{[0,t]}c(\kappa)\,\varphi(\kappa)\,d\kappa\qquad\text{for all }t\in[0,T],$$
--   where the integral is the Lebesgue (lower) integral of a $[0,\infty]$-valued function. Then
--   $$\varphi(t)\le\alpha\,\exp\Big(\int_0^t c(\kappa)\,d\kappa\Big)\qquad\text{for all }t\in[0,T].$$
--
--   In the proof of Theorem 1.2 the function $\varphi$ is the expectation of the (shifted, nonnegative) modulated energy $F_N(x^t_N,\mu^t)$, and $c$ is a multiple of $\|\mu^\kappa\|_{L^\infty}^{(s+2)/d}$ or of a continuous majorant of it. The finiteness hypothesis on $\varphi$ cannot be dropped: $\varphi\equiv\infty$ satisfies the integral inequality whenever $c\not\equiv0$. No measurability of $\varphi$ is assumed.
--
--   **Formalization Note** Values are in `ℝ≥0∞`; the integral over $[0,t]$ is `∫⁻ κ in Icc 0 t, ENNReal.ofReal (c κ) * φ κ`, and the exponent is the interval integral `∫ κ in (0 : ℝ)..t, c κ`.
-- source:
--   Rosenzweig–Serfaty, Global-in-time mean-field convergence for singular Riesz-type diffusive flows, arXiv:2108.09878v1, pp. 37–38, the Gronwall–Bellman lemma applied to (7.1) and (7.11) to obtain (7.5) and (7.12); classical statement: T. H. Gronwall (1919), R. Bellman (1943).

import Mathlib

open MeasureTheory Set
open scoped NNReal ENNReal

namespace RieszMF.Global

/-- The Gronwall–Bellman lemma in integral form, used for (7.5) and (7.12) (pp. 37–38), stated for
`[0, ∞]`-valued functions: if `c ≥ 0` is continuous, `φ` is bounded by a finite constant on
`[0, T]`, and `φ(t) ≤ α + ∫_{[0,t]} c φ` for `t ∈ [0, T]`, then
`φ(t) ≤ α exp(∫_0^t c)` for `t ∈ [0, T]`. No measurability of `φ` is required. -/
theorem gronwall_lintegral :
    ∀ (φ : ℝ → ℝ≥0∞) (c : ℝ → ℝ) (α B : ℝ≥0∞) (T : ℝ),
      Continuous c → (∀ x, 0 ≤ c x) → B ≠ ⊤ → (∀ t ∈ Icc 0 T, φ t ≤ B) →
      (∀ t ∈ Icc 0 T, φ t ≤ α + ∫⁻ κ in Icc 0 t, ENNReal.ofReal (c κ) * φ κ) →
      ∀ t ∈ Icc 0 T, φ t ≤ α * ENNReal.ofReal (Real.exp (∫ κ in (0 : ℝ)..t, c κ)) := by sorry

end RieszMF.Global
