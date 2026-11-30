-- Prove2me | Theorems.hex_25.hex_cb.Thm_EthierKurtz_levy_type_martingale_existence
-- name    : EthierKurtz.levy_type_martingale_existence
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-27T12:06:35.831802+00:00
-- url     : https://prove2.me/theorems/25cb9cd1-0086-46ae-9312-38d02f4f7225
-- title:
--   Theorem 3.3 (existence half) — Lévy-type martingale problem has a solution
-- statement:
--   Let $d\ge 1$ and write points of space–time as $z=(t,x)\in[0,\infty)\times\mathbb R^d$. Assume:
--
--   1. the covariance field $a(t,x)$ is a continuous, bounded, symmetric linear map on $\mathbb R^d$ with $\langle u,a(t,x)u\rangle>0$ for every $u\neq0$;
--   2. the drift $b(t,x)\in\mathbb R^d$ is Borel measurable and bounded;
--   3. for each $(t,x)$, $\nu(t,x,dy)$ is a measure of jump displacements with $\int \frac{|y|^2}{1+|y|^2}\,\nu(t,x,dy)<\infty$, and for every Borel set $\Gamma$ the weighted mass $(t,x)\mapsto\int_\Gamma \frac{|y|^2}{1+|y|^2}\,\nu(t,x,dy)$ is bounded and continuous;
--   4. $\mu$ is a probability measure on $\mathbb R^d$.
--
--   Let $L_t$ be the compensated Lévy-type operator
--   $$L_tf(x)=\tfrac12\sum_{i,j}a_{ij}(t,x)\,\partial_{ij}f(x)+\nabla f(x)\cdot b(t,x)+\int\Big(f(x+y)-f(x)-\frac{\nabla f(x)\cdot y}{1+|y|^2}\Big)\nu(t,x,dy)$$
--   acting on $f\in C_c^\infty(\mathbb R^d)$. A *solution* of the martingale problem for $(L_t,\mu)$ on a probability space $(\Omega,\mathcal F,P)$ is a jointly measurable process $X$ with $X_0\sim\mu$ such that
--   $$E\Big[\Big(f(X_t)-f(X_s)-\int_s^t L_uf(X_u)\,du\Big)\prod_{i=1}^n h_i(X_{r_i})\Big]=0$$
--   for all $f\in C_c^\infty$, $0\le r_1,\dots,r_n\le s\le t$ and bounded continuous $h_i$.
--
--   **Statement.** Under these hypotheses, for every initial law $\mu$ there exist a probability space and a solution $X$ of the martingale problem for $(L_t,\mu)$.
--
--   This is the existence half of the well-posedness theorem of Ethier–Kurtz, Chapter 8, Theorem 3.3 (due to Stroock). Together with uniqueness of finite-dimensional distributions it yields the full well-posedness statement.
--
--   **Formalization Note.** The hypotheses and the solution predicate `SolvesLevyTypeMartingaleProblem` are verbatim those of `EthierKurtz.levy_type_martingale_well_posed`; the sample space is a `Type` with an arbitrary σ-algebra.
-- source:
--   Stewart N. Ethier and Thomas G. Kurtz, Markov Processes: Characterization and Convergence, Wiley, 1986, Chapter 8, Section 3, Theorem 3.3 and equation (3.21), printed pp. 379–380 (existence part); D. W. Stroock, Diffusion processes associated with Lévy generators, Z. Wahrsch. verw. Gebiete 32 (1975) 209–244.

import Definitions.hex_ad.hex_e6.Def_EthierKurtz_levyTypeOperator
import Definitions.hex_e9.hex_94.Def_EthierKurtz_SolvesLevyTypeMartingaleProblem

open MeasureTheory Filter
open scoped NNReal Topology ContDiff

theorem EthierKurtz.levy_type_martingale_existence (d : ℕ) [NeZero d]
    (a : ℝ≥0 × EuclideanSpace ℝ (Fin d) →
      EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))
    (b : ℝ≥0 × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (ν : ℝ≥0 × EuclideanSpace ℝ (Fin d) → Measure (EuclideanSpace ℝ (Fin d)))
    (ha : Continuous a) (hb : Measurable b)
    (hbounded : ∃ M : ℝ, ∀ z, ‖a z‖ ≤ M ∧ ‖b z‖ ≤ M)
    (hsym : ∀ z u v, inner ℝ (a z u) v = inner ℝ u (a z v))
    (hpos : ∀ z u, u ≠ 0 → 0 < inner ℝ u (a z u))
    (hfinite : ∀ z, Integrable (fun y : EuclideanSpace ℝ (Fin d) =>
      ‖y‖ ^ 2 / (1 + ‖y‖ ^ 2)) (ν z))
    (hsetwise : ∀ Γ : Set (EuclideanSpace ℝ (Fin d)), MeasurableSet Γ →
      Continuous (fun z => ∫ y in Γ, ‖y‖ ^ 2 / (1 + ‖y‖ ^ 2) ∂(ν z)) ∧
      ∃ M : ℝ, ∀ z, |∫ y in Γ, ‖y‖ ^ 2 / (1 + ‖y‖ ^ 2) ∂(ν z)| ≤ M)
    (μ : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure μ] :
    ∃ (Ω : Type) (m : MeasurableSpace Ω),
      letI : MeasurableSpace Ω := m
      ∃ P : Measure Ω, IsProbabilityMeasure P ∧
        ∃ X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d),
          SolvesLevyTypeMartingaleProblem a b ν μ P X := by sorry
