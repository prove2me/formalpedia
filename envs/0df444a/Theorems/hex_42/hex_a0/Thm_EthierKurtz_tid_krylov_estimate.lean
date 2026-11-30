-- Prove2me | Theorems.hex_42.hex_a0.Thm_EthierKurtz_tid_krylov_estimate
-- name    : EthierKurtz.tid_krylov_estimate
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-27T15:21:44.446833+00:00
-- url     : https://prove2.me/theorems/42a0b0a1-6501-4b32-9d20-ba2a68316ab1
-- title:
--   Krylov estimate for diffusions with small oscillation
-- statement:
--   Let $d\ge1$ and $0<c\le M$. There are $\varepsilon>0$, an exponent $p>\frac{d+2}2$, $\lambda>0$ and $C\ge0$ with the following property.
--
--   Let $a:[0,\infty)\times\mathbb R^d\to\mathbb R^{d\times d}$ and $b:[0,\infty)\times\mathbb R^d\to\mathbb R^d$ be measurable, with $a$ symmetric, $c|\theta|^2\le\langle\theta,a(t,x)\theta\rangle$, $\|a\|\le M$, $|b|\le M$, and suppose there is a measurable $a_0(t)$ with $\|a(t,x)-a_0(t)\|\le\varepsilon$ for all $t,x$. Let $X$ be a process with continuous paths solving the martingale problem for $L_t=\tfrac12\sum a^{ij}(t,x)\partial_i\partial_j+\sum b^i(t,x)\partial_i$ with any initial law $\mu$. Then for every bounded measurable $g:\mathbb R\times\mathbb R^d\to\mathbb R$,
--   $$\Big|\mathbb E\int_0^\infty e^{-\lambda t}g(t,X_t)\,dt\Big|\le C\,\|g\|_{L^p(\mathbb R\times\mathbb R^d)}.$$
--
--   The constants do not depend on $a$, $b$, $\mu$ or the solution. The estimate says that the occupation measure of $X$ has a density in $L^{p'}$; it is the tool for passing to limits in martingale problems with measurable coefficients and for proving uniqueness under small oscillation.
--
--   **Formalization Note** `SolvesTimeInhomogeneousDiffusion a b μ P X` is the martingale problem with $C_c^\infty$ test functions and bounded continuous history functions; the bound is stated in $[0,\infty]$, so $\|g\|_{L^p}=\infty$ is allowed.
-- source:
--   Stroock–Varadhan, Multidimensional Diffusion Processes (Springer 1979), Chapter 7, §7.1 (the a priori $L^p$ bound for the resolvent of a solution of the martingale problem when $a$ has small oscillation); Krylov, Controlled Diffusion Processes (Springer 1980), Ch. 2, §2.

import Definitions.hex_1b.hex_28.Def_EthierKurtz_diffusionOperator
import Definitions.hex_af.hex_6f.Def_EthierKurtz_SolvesTimeInhomogeneousDiffusion

open MeasureTheory Filter
open scoped NNReal Topology ContDiff ENNReal

namespace EthierKurtz

theorem tid_krylov_estimate (d : ℕ) [NeZero d] (c M : ℝ) (hc : 0 < c) :
    ∃ ε : ℝ, 0 < ε ∧ ∃ p : ℝ, ((d : ℝ) + 2) / 2 < p ∧ ∃ lam : ℝ, 0 < lam ∧
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (a : ℝ≥0 × EuclideanSpace ℝ (Fin d) →
        EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))
      (b : ℝ≥0 × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)),
      Measurable a → Measurable b →
      (∀ z u v, inner ℝ (a z u) v = inner ℝ u (a z v)) →
      (∀ z (θ : EuclideanSpace ℝ (Fin d)), c * ‖θ‖ ^ 2 ≤ inner ℝ θ (a z θ)) →
      (∀ z, ‖a z‖ ≤ M ∧ ‖b z‖ ≤ M) →
      (∃ a₀ : ℝ≥0 → EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d),
        Measurable a₀ ∧ ∀ (t : ℝ≥0) (x : EuclideanSpace ℝ (Fin d)), ‖a (t, x) - a₀ t‖ ≤ ε) →
      ∀ (μ : Measure (EuclideanSpace ℝ (Fin d))), IsProbabilityMeasure μ →
      ∀ (Ω : Type) (m : MeasurableSpace Ω),
        letI : MeasurableSpace Ω := m
        ∀ P : Measure Ω, IsProbabilityMeasure P →
          ∀ X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d),
            (∀ w, Continuous (fun t => X t w)) →
            SolvesTimeInhomogeneousDiffusion a b μ P X →
            ∀ g : ℝ × EuclideanSpace ℝ (Fin d) → ℝ, Measurable g →
              (∃ B : ℝ, ∀ z, |g z| ≤ B) →
              ENNReal.ofReal |∫ w, (∫ t in Set.Ioi (0 : ℝ),
                  Real.exp (-(lam * t)) * g (t, X t.toNNReal w)) ∂P| ≤
                ENNReal.ofReal C * eLpNorm g (ENNReal.ofReal p) volume := by sorry

end EthierKurtz
