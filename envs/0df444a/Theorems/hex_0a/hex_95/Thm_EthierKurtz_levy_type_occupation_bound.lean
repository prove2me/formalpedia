-- Prove2me | Theorems.hex_0a.hex_95.Thm_EthierKurtz_levy_type_occupation_bound
-- name    : EthierKurtz.levy_type_occupation_bound
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-27T18:09:39.768164+00:00
-- url     : https://prove2.me/theorems/0a95ea81-612c-5d51-ba35-642bf473613b
-- title:
--   Krylov-type occupation bound for Lévy-type martingale problem solutions
-- statement:
--   Let $d\ge1$, let $a(t,x)$ be a covariance field on $[0,\infty)\times\mathbb R^d$ and let $\nu(t,x,dy)$ be a family of jump measures with $\int\frac{|y|^2}{1+|y|^2}\nu(t,x,dy)<\infty$ such that for every Borel $\Gamma$ the weighted mass $(t,x)\mapsto\int_\Gamma\frac{|y|^2}{1+|y|^2}\nu(t,x,dy)$ is bounded and continuous. Fix a probability measure $\mu$ on $\mathbb R^d$ and a bound $M$. For a bounded measurable drift $b$, $L^b_t$ denotes the Lévy-type operator
--   $$L^b_tf(x)=\tfrac12\sum_{i,j}a_{ij}(t,x)\partial_{ij}f(x)+\nabla f(x)\cdot b(t,x)+\int\Big(f(x+y)-f(x)-\frac{\nabla f(x)\cdot y}{1+|y|^2}\Big)\nu(t,x,dy),$$
--   and a *solution* is a jointly measurable process $X$ with $X_0\sim\mu$ solving the martingale problem for $(L^b_t,\mu)$ in the sense of `SolvesLevyTypeMartingaleProblem` (all $f\in C_c^\infty$ tested against finite bounded-continuous histories).
--
--   Assume in addition that $a$ is continuous, symmetric, bounded by $M$ and positive definite at every point. Then there is $p>1$ such that for all $T,R\ge0$ and $\varepsilon>0$ there is a constant $N$ with the following property: for every measurable drift $b$ with $|b|\le M$, every solution $X$ and every measurable $g:\mathbb R\times\mathbb R^d\to[0,1]$,
--   $$E\int_0^T g(u,X_u)\,\mathbf 1_{\{|X_u|\le R\}}\,du\ \le\ N\Big(\int_0^T\!\!\int_{|x|\le R}g(u,x)^p\,dx\,du\Big)^{1/p}+\varepsilon .$$
--
--   This is Krylov's estimate in a localized form: the occupation measure of a solution on a compact space–time region is controlled by an $L^p$ norm, uniformly in the drift. It is the estimate that allows passing to the limit in the drift term $\int\nabla f(X_u)\cdot b(u,X_u)\,du$ when $b$ is only measurable. The additive $\varepsilon$ accounts for the probability of leaving a large ball before time $T$.
-- source:
--   Stewart N. Ethier and Thomas G. Kurtz, Markov Processes: Characterization and Convergence, Wiley, 1986, Chapter 8, Section 3, Theorem 3.3 (existence part, pp. 379-380); D. W. Stroock, Diffusion processes associated with Lévy generators, Z. Wahrsch. verw. Gebiete 32 (1975) 209-244; N. V. Krylov, Controlled Diffusion Processes (1980), Section 2.2-2.3 (Krylov estimates); Stroock (1975), Section 4

import Definitions.hex_ad.hex_e6.Def_EthierKurtz_levyTypeOperator
import Definitions.hex_e9.hex_94.Def_EthierKurtz_SolvesLevyTypeMartingaleProblem

open MeasureTheory Filter
open scoped NNReal Topology ContDiff ENNReal

theorem EthierKurtz.levy_type_occupation_bound (d : ℕ) [NeZero d]
    (a : ℝ≥0 × EuclideanSpace ℝ (Fin d) →
      EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))
    (ν : ℝ≥0 × EuclideanSpace ℝ (Fin d) → Measure (EuclideanSpace ℝ (Fin d)))
    (M : ℝ) (ha : Continuous a) (hA : ∀ z, ‖a z‖ ≤ M)
    (hsym : ∀ z u v, inner ℝ (a z u) v = inner ℝ u (a z v))
    (hpos : ∀ z u, u ≠ 0 → 0 < inner ℝ u (a z u))
    (hfinite : ∀ z, Integrable (fun y : EuclideanSpace ℝ (Fin d) =>
      ‖y‖ ^ 2 / (1 + ‖y‖ ^ 2)) (ν z))
    (hsetwise : ∀ Γ : Set (EuclideanSpace ℝ (Fin d)), MeasurableSet Γ →
      Continuous (fun z => ∫ y in Γ, ‖y‖ ^ 2 / (1 + ‖y‖ ^ 2) ∂(ν z)) ∧
      ∃ M : ℝ, ∀ z, |∫ y in Γ, ‖y‖ ^ 2 / (1 + ‖y‖ ^ 2) ∂(ν z)| ≤ M)
    (μ : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure μ] :
    ∃ p : ℝ, 1 < p ∧ ∀ (T R ε : ℝ), 0 < ε → ∃ N : ℝ, 0 ≤ N ∧
      ∀ b : ℝ≥0 × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d),
        Measurable b → (∀ z, ‖b z‖ ≤ M) →
        ∀ (Ω : Type) (m : MeasurableSpace Ω),
          letI : MeasurableSpace Ω := m
          ∀ P : Measure Ω, IsProbabilityMeasure P →
            ∀ X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d),
              SolvesLevyTypeMartingaleProblem a b ν μ P X →
              ∀ g : ℝ × EuclideanSpace ℝ (Fin d) → ℝ, Measurable g → (∀ z, 0 ≤ g z ∧ g z ≤ 1) →
                ∫⁻ w, (∫⁻ u in Set.Icc (0 : ℝ) T,
                    (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R).indicator
                      (fun x => ENNReal.ofReal (g (u, x))) (X u.toNNReal w)) ∂P ≤
                  ENNReal.ofReal N *
                    (∫⁻ z in Set.Icc (0 : ℝ) T ×ˢ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R,
                      ENNReal.ofReal (g z) ^ p) ^ (1 / p) + ENNReal.ofReal ε := by sorry
