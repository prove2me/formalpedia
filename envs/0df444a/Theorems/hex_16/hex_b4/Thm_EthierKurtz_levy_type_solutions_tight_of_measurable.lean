-- Prove2me | Theorems.hex_16.hex_b4.Thm_EthierKurtz_levy_type_solutions_tight_of_measurable
-- name    : EthierKurtz.levy_type_solutions_tight_of_measurable
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-27T18:54:12.229163+00:00
-- url     : https://prove2.me/theorems/16b4631c-28ef-40ac-b885-effc3fc89ed9
-- title:
--   Uniform tightness and stochastic continuity of Lévy-type martingale problem solutions (measurable covariance)
-- statement:
--   Let $d\ge1$, let $a(t,x)$ be a covariance field on $[0,\infty)\times\mathbb R^d$ and let $\nu(t,x,dy)$ be a family of jump measures with $\int\frac{|y|^2}{1+|y|^2}\nu(t,x,dy)<\infty$ such that for every Borel $\Gamma$ the weighted mass $(t,x)\mapsto\int_\Gamma\frac{|y|^2}{1+|y|^2}\nu(t,x,dy)$ is bounded and continuous. Fix a probability measure $\mu$ on $\mathbb R^d$ and a bound $M$. For a bounded measurable drift $b$, $L^b_t$ denotes the Lévy-type operator
--   $$L^b_tf(x)=\tfrac12\sum_{i,j}a_{ij}(t,x)\partial_{ij}f(x)+\nabla f(x)\cdot b(t,x)+\int\Big(f(x+y)-f(x)-\frac{\nabla f(x)\cdot y}{1+|y|^2}\Big)\nu(t,x,dy),$$
--   and a *solution* is a jointly measurable process $X$ with $X_0\sim\mu$ solving the martingale problem for $(L^b_t,\mu)$ in the sense of `SolvesLevyTypeMartingaleProblem` (all $f\in C_c^\infty$ tested against finite bounded-continuous histories).
--
--   Assume in addition that $a$ is Borel measurable and $\|a(t,x)\|\le M$ for all $(t,x)$. Then the class of all solutions, over all drifts $b$ with $|b|\le M$, is uniformly tight and uniformly continuous in probability on bounded time intervals: for all $T\ge0$ and $\varepsilon>0$,
--   1. there is $R$ such that $P(|X_t|>R)\le\varepsilon$ for every such solution and every $t\le T$;
--   2. there is $\delta>0$ such that $P(|X_t-X_s|>\varepsilon)\le\varepsilon$ for every such solution and all $s,t\le T$ with $|t-s|\le\delta$.
--
--   These are the a priori estimates that make families of approximate solutions relatively compact in the sense of finite-dimensional distributions. The first item follows from a slowly growing Lyapunov function adapted to the tails of $\nu$ on compact sets, the second from the martingale problem applied to localized test functions.
--
--   **Formalization Note.** Compared with `EthierKurtz.levy_type_solutions_tight`, the covariance field $a$ is additionally assumed measurable. Without it the time integral of $L^b_tf(X_t)$ in the martingale identity may fail to be a measurable function of the sample point, in which case the formal (Bochner) expectation is $0$ by convention and the identity carries no information; measurability of $a$ (e.g. continuity, as in the existence theorem) restores the intended meaning.
-- source:
--   Stewart N. Ethier and Thomas G. Kurtz, Markov Processes: Characterization and Convergence, Wiley, 1986, Chapter 8, Section 3, Theorem 3.3 (existence part, pp. 379-380); D. W. Stroock, Diffusion processes associated with Lévy generators, Z. Wahrsch. verw. Gebiete 32 (1975) 209-244; tightness estimates as in Stroock (1975), Section 3

import Definitions.hex_ad.hex_e6.Def_EthierKurtz_levyTypeOperator
import Definitions.hex_e9.hex_94.Def_EthierKurtz_SolvesLevyTypeMartingaleProblem

open MeasureTheory Filter
open scoped NNReal Topology ContDiff

theorem EthierKurtz.levy_type_solutions_tight_of_measurable (d : ℕ) [NeZero d]
    (a : ℝ≥0 × EuclideanSpace ℝ (Fin d) →
      EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))
    (ν : ℝ≥0 × EuclideanSpace ℝ (Fin d) → Measure (EuclideanSpace ℝ (Fin d)))
    (M : ℝ) (hA : ∀ z, ‖a z‖ ≤ M) (ha : Measurable a)
    (hfinite : ∀ z, Integrable (fun y : EuclideanSpace ℝ (Fin d) =>
      ‖y‖ ^ 2 / (1 + ‖y‖ ^ 2)) (ν z))
    (hsetwise : ∀ Γ : Set (EuclideanSpace ℝ (Fin d)), MeasurableSet Γ →
      Continuous (fun z => ∫ y in Γ, ‖y‖ ^ 2 / (1 + ‖y‖ ^ 2) ∂(ν z)) ∧
      ∃ M : ℝ, ∀ z, |∫ y in Γ, ‖y‖ ^ 2 / (1 + ‖y‖ ^ 2) ∂(ν z)| ≤ M)
    (μ : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure μ] :
    (∀ (T : ℝ≥0) (ε : ℝ), 0 < ε → ∃ R : ℝ,
      ∀ b : ℝ≥0 × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d),
        Measurable b → (∀ z, ‖b z‖ ≤ M) →
        ∀ (Ω : Type) (m : MeasurableSpace Ω),
          letI : MeasurableSpace Ω := m
          ∀ P : Measure Ω, IsProbabilityMeasure P →
            ∀ X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d),
              SolvesLevyTypeMartingaleProblem a b ν μ P X →
              ∀ t : ℝ≥0, t ≤ T → P {w | R < ‖X t w‖} ≤ ENNReal.ofReal ε) ∧
    (∀ (T : ℝ≥0) (ε : ℝ), 0 < ε → ∃ δ : ℝ, 0 < δ ∧
      ∀ b : ℝ≥0 × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d),
        Measurable b → (∀ z, ‖b z‖ ≤ M) →
        ∀ (Ω : Type) (m : MeasurableSpace Ω),
          letI : MeasurableSpace Ω := m
          ∀ P : Measure Ω, IsProbabilityMeasure P →
            ∀ X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d),
              SolvesLevyTypeMartingaleProblem a b ν μ P X →
              ∀ s t : ℝ≥0, s ≤ T → t ≤ T → dist s t ≤ δ →
                P {w | ε < ‖X t w - X s w‖} ≤ ENNReal.ofReal ε) := by sorry
