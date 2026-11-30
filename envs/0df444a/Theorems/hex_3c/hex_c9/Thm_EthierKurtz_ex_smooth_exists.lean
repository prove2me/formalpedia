-- Prove2me | Theorems.hex_3c.hex_c9.Thm_EthierKurtz_ex_smooth_exists
-- name    : EthierKurtz.ex_smooth_exists
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-27T17:36:43.682152+00:00
-- url     : https://prove2.me/theorems/3cc96129-a214-5874-86b0-c43b95bc24db
-- title:
--   Existence for the martingale problem with regular elliptic coefficients, with a uniform fourth-moment bound
-- statement:
--   This is the existence theorem for the martingale problem of a time-inhomogeneous diffusion with **regular** coefficients, together with a uniform moment bound on the increments of the solution.
--
--   Fix a dimension $d$, an ellipticity constant $c>0$ and a bound $M\ge0$. Let
--   $$
--   a:[0,\infty)\times\mathbb R^d\to\mathbb R^{d\times d},\qquad b:[0,\infty)\times\mathbb R^d\to\mathbb R^d
--   $$
--   satisfy:
--
--   1. $a$ is locally Lipschitz in $(t,x)$ (as a map into operators on $\mathbb R^d$) and $b$ is continuous;
--   2. each $a(t,x)$ is symmetric and uniformly elliptic: $\langle\theta,a(t,x)\theta\rangle\ge c\,|\theta|^2$ for all $\theta\in\mathbb R^d$;
--   3. $\|a(t,x)\|\le M$ and $|b(t,x)|\le M$ for all $(t,x)$.
--
--   Then there is a constant $K\ge0$, depending only on $d$ and $M$ (and not on $a$, $b$ or the initial law), such that for every probability measure $\mu$ on $\mathbb R^d$ there exist a probability space $(\Omega,\mathcal F,P)$ and a process $X=(X_t)_{t\ge0}$ with continuous paths which solves the martingale problem for
--   $$
--   L_t f(x)=\tfrac12\sum_{i,j}a_{ij}(t,x)\,\partial_i\partial_j f(x)+\sum_i b_i(t,x)\,\partial_i f(x)
--   $$
--   with initial law $\mu$ (in the sense of `SolvesTimeInhomogeneousDiffusion`: $X$ is jointly measurable, $X_0\sim\mu$, and for every smooth compactly supported $f$, all $0\le s\le t$ and all bounded continuous functionals of the path up to time $s$, the process $f(X_t)-f(X_s)-\int_s^t L_uf(X_u)\,du$ is orthogonal to them), and moreover
--   $$
--   \mathbb E_P\big[|X_t-X_s|^4\big]\le K\,|t-s|^2\qquad\text{whenever }|t-s|\le1 .
--   $$
--
--   This is a special case of the Stroock–Varadhan existence theorem for bounded continuous coefficients; the uniform increment bound is what makes the family of such solutions tight, so it can be used to pass to limits of solutions for smoothed coefficients.
--
--   **Formalization Note** Operators are continuous linear maps on `EuclideanSpace ℝ (Fin d)`; time is `ℝ≥0`, and the expectation of the fourth power is a lower Lebesgue integral of the extended norm. The local Lipschitz hypothesis on $a$ is used only to obtain a continuous symmetric square root $\sigma$ with $\sigma^2=a$.
-- source:
--   Stroock–Varadhan, Multidimensional Diffusion Processes (1979), Theorem 6.1.7 (existence for bounded continuous coefficients, via Markov-chain approximation, Section 6.1 and Theorem 11.2.3); Ethier–Kurtz, Markov Processes: Characterization and Convergence (1986), Ch. 5, Theorem 3.10 (existence of solutions of the martingale problem for bounded continuous a, b) and Ch. 3, Proposition 10.3 (moment criterion)

import Definitions.hex_1b.hex_28.Def_EthierKurtz_diffusionOperator
import Definitions.hex_af.hex_6f.Def_EthierKurtz_SolvesTimeInhomogeneousDiffusion
import Mathlib

open MeasureTheory Filter
open scoped NNReal Topology ContDiff ENNReal

namespace EthierKurtz

theorem ex_smooth_exists (d : ℕ) (c M : ℝ) (hc : 0 < c) (hM : 0 ≤ M) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (a : ℝ≥0 × EuclideanSpace ℝ (Fin d) →
        EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))
      (b : ℝ≥0 × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)),
      LocallyLipschitz a → Continuous b →
      (∀ z u v, inner ℝ (a z u) v = inner ℝ u (a z v)) →
      (∀ z (θ : EuclideanSpace ℝ (Fin d)), c * ‖θ‖ ^ 2 ≤ inner ℝ θ (a z θ)) →
      (∀ z, ‖a z‖ ≤ M ∧ ‖b z‖ ≤ M) →
      ∀ (μ : Measure (EuclideanSpace ℝ (Fin d))), IsProbabilityMeasure μ →
      ∃ (Ω : Type) (m : MeasurableSpace Ω),
        letI : MeasurableSpace Ω := m
        ∃ P : Measure Ω, IsProbabilityMeasure P ∧
          ∃ X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d),
            (∀ w, Continuous (fun t => X t w)) ∧
            SolvesTimeInhomogeneousDiffusion a b μ P X ∧
            ∀ s t : ℝ≥0, dist s t ≤ 1 →
              ∫⁻ w, ‖X t w - X s w‖ₑ ^ 4 ∂P ≤ ENNReal.ofReal (K * dist s t ^ 2) := by sorry

end EthierKurtz
