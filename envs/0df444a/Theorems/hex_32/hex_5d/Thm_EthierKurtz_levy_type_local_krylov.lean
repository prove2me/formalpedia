-- Prove2me | Theorems.hex_32.hex_5d.Thm_EthierKurtz_levy_type_local_krylov
-- name    : EthierKurtz.levy_type_local_krylov
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-27T20:00:50.516313+00:00
-- url     : https://prove2.me/theorems/325d1f16-998b-5310-837c-91c116f62912
-- title:
--   Localized Krylov estimate on a small space–time cell (Lévy-type operators)
-- statement:
--   This is a localized Krylov estimate for Lévy-type martingale problems on a small space–time cell where the diffusion matrix is nearly constant and small jumps carry little mass.
--
--   Let $d\ge1$ and let $a_0$ be a symmetric $d\times d$ matrix with $\langle u,a_0u\rangle\ge c|u|^2$ for some $c>0$. Write $w(y)=\frac{|y|^2}{1+|y|^2}$. Then there is $\varepsilon>0$, depending only on $d$, $a_0$ and $c$, with the following property. For all $M\in\mathbb R$, $r,\delta,\rho>0$, $t_0\ge0$ and $x_0\in\mathbb R^d$ there is a constant $N\ge0$ such that, whenever
--
--   1. $a,b$ are measurable coefficients on $[0,\infty)\times\mathbb R^d$ with $\|a\|\le M$ and $|b|\le M$;
--   2. $\nu(t,x,dy)$ is a jump kernel with $\int w\,d\nu(t,x)\le M$, each $w$ integrable against $\nu(t,x)$, and $(t,x)\mapsto\int_\Gamma w\,d\nu(t,x)$ measurable for every Borel $\Gamma$;
--   3. on the enlarged cell $\{|t-t_0|\le2\delta,\ |x-x_0|\le4r\}$ one has $\|a(t,x)-a_0\|\le\varepsilon$ and $\int_{|y|\le\rho}w(y)\,\nu(t,x,dy)\le\varepsilon$;
--
--   then for every initial law $\mu$, every solution $X$ of the martingale problem for the Lévy-type operator $L_t$ with coefficients $(a,b,\nu)$ and every measurable $g:\mathbb R\times\mathbb R^d\to[0,1]$, writing $V=[t_0-\delta,t_0+\delta]\times\overline B(x_0,r)$,
--   $$E\int_0^\infty e^{-t}\,\mathbf 1_V\,g(t,X_t)\,dt\ \le\ N\,\big\|\mathbf 1_V\,g\big\|_{L^{d+3}(\mathbb R\times\mathbb R^d)} .$$
--
--   The constant $N$ does not depend on the coefficients outside the stated bounds, on the solution, or on $g$; in particular it is uniform over all measurable drifts $b$ with $|b|\le M$. Covering a compact space–time region by finitely many such cells (using continuity of the diffusion matrix and of the small-jump mass) yields the localized occupation bound used to pass to the limit in the drift term of the martingale problem.
--
--   **Formalization Note** The exponent is $p=d+3$, the exponent of the explicit potential estimates `EthierKurtz.levy_potential_estimates_explicit`. The occupation functional is written as an iterated lower Lebesgue integral of $e^{-t}\mathbf 1_V g(t,X_t)$ over $t>0$, and the $L^p$ norm is `eLpNorm` on $\mathbb R\times\mathbb R^d$ with Lebesgue measure.
-- source:
--   N. V. Krylov, Controlled Diffusion Processes (1980), Section 2.2-2.3 (Krylov estimates, localization by cutoffs); D. W. Stroock, Diffusion processes associated with Lévy generators, Z. Wahrsch. verw. Gebiete 32 (1975) 209-244, Section 4 (local estimates for Lévy-type operators); Ethier-Kurtz, Markov Processes: Characterization and Convergence (1986), Chapter 8, Section 3, proof of Theorem 3.3

import Definitions.hex_ad.hex_e6.Def_EthierKurtz_levyTypeOperator
import Definitions.hex_e9.hex_94.Def_EthierKurtz_SolvesLevyTypeMartingaleProblem

open MeasureTheory Filter
open scoped NNReal Topology ContDiff ENNReal

theorem EthierKurtz.levy_type_local_krylov (d : ℕ) [NeZero d]
    (a₀ : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)) (c : ℝ) (hc : 0 < c)
    (hsym₀ : ∀ u v, inner ℝ (a₀ u) v = inner ℝ u (a₀ v))
    (hell₀ : ∀ u, c * ‖u‖ ^ 2 ≤ inner ℝ u (a₀ u)) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ (M r δ ρ t₀ : ℝ) (x₀ : EuclideanSpace ℝ (Fin d)),
      0 < r → 0 < δ → 0 < ρ → 0 ≤ t₀ → ∃ N : ℝ, 0 ≤ N ∧
      ∀ (a : ℝ≥0 × EuclideanSpace ℝ (Fin d) →
          EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))
        (b : ℝ≥0 × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
        (ν : ℝ≥0 × EuclideanSpace ℝ (Fin d) → Measure (EuclideanSpace ℝ (Fin d))),
        Measurable a → Measurable b → (∀ z, ‖a z‖ ≤ M ∧ ‖b z‖ ≤ M) →
        (∀ z, Integrable (fun y : EuclideanSpace ℝ (Fin d) => ‖y‖ ^ 2 / (1 + ‖y‖ ^ 2)) (ν z)) →
        (∀ Γ : Set (EuclideanSpace ℝ (Fin d)), MeasurableSet Γ →
          Measurable (fun z => ∫ y in Γ, ‖y‖ ^ 2 / (1 + ‖y‖ ^ 2) ∂(ν z))) →
        (∀ z, ∫ y, ‖y‖ ^ 2 / (1 + ‖y‖ ^ 2) ∂(ν z) ≤ M) →
        (∀ (t : ℝ≥0) (x : EuclideanSpace ℝ (Fin d)), |(t : ℝ) - t₀| ≤ 2 * δ →
          dist x x₀ ≤ 4 * r → ‖a (t, x) - a₀‖ ≤ ε ∧
            ∫ y in Metric.closedBall 0 ρ, ‖y‖ ^ 2 / (1 + ‖y‖ ^ 2) ∂(ν (t, x)) ≤ ε) →
        ∀ (μ : Measure (EuclideanSpace ℝ (Fin d))) (Ω : Type) [MeasurableSpace Ω]
          (P : Measure Ω) [IsProbabilityMeasure P] (X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)),
          EthierKurtz.SolvesLevyTypeMartingaleProblem a b ν μ P X →
          ∀ g : ℝ × EuclideanSpace ℝ (Fin d) → ℝ, Measurable g → (∀ z, 0 ≤ g z ∧ g z ≤ 1) →
            ∫⁻ w, (∫⁻ t in Set.Ioi (0 : ℝ), ENNReal.ofReal (Real.exp (-t) *
              (Set.Icc (t₀ - δ) (t₀ + δ) ×ˢ Metric.closedBall x₀ r).indicator g
                (t, X t.toNNReal w))) ∂P ≤
              ENNReal.ofReal N * eLpNorm ((Set.Icc (t₀ - δ) (t₀ + δ) ×ˢ
                Metric.closedBall x₀ r).indicator g) (ENNReal.ofReal ((d : ℝ) + 3)) volume := by sorry
