-- Prove2me | Theorems.hex_0a.hex_43.Thm_EthierKurtz_levy_type_chain_approximation
-- name    : EthierKurtz.levy_type_chain_approximation
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-27T19:09:35.380641+00:00
-- url     : https://prove2.me/theorems/0a43badd-fbe7-4a7c-b495-07428084f186
-- title:
--   Approximating chains solve the Lévy-type martingale problem asymptotically
-- statement:
--   Existence of asymptotic solutions (approximating Markov chains) for a Lévy-type martingale problem.
--
--   Let $a$ be a bounded measurable field of symmetric positive semidefinite matrices on $\mathbb R_{\ge0}\times\mathbb R^d$, $b$ a bounded measurable drift, and $\nu(t,x)$ Lévy measures with $\int\frac{|y|^2}{1+|y|^2}\nu(t,x)(dy)<\infty$ such that $z\mapsto\int_\Gamma\frac{|y|^2}{1+|y|^2}\nu(z)(dy)$ is continuous and bounded for every Borel set $\Gamma$. Let $L$ be the Lévy-type operator
--   $$
--   Lf(t,x)=\tfrac12\sum_{i,j}a_{ij}(t,x)\,\partial_{ij}f(x)+b(t,x)\cdot\nabla f(x)+\int\Big(f(x+y)-f(x)-\frac{y\cdot\nabla f(x)}{1+|y|^2}\Big)\nu(t,x)(dy),
--   $$
--   and let $\mu$ be a probability measure on $\mathbb R^d$.
--
--   **Theorem.** There are probability spaces $(\Omega_n,P_n)$ and jointly measurable processes $X^n$ with $X^n_0\sim\mu$ such that
--
--   1. each $X^n$ is bounded in probability and continuous in probability on every compact time interval;
--   2. the $X^n$ solve the martingale problem for $L$ asymptotically: for every $f\in C_c^\infty(\mathbb R^d)$, $T\ge0$ and $\varepsilon>0$ there is $n_0$ such that for all $n\ge n_0$, $0\le s\le t\le T$, times $r_1,\dots,r_k\le s$ and bounded continuous $h_i$ with $\|h_i\|_\infty\le1$,
--   $$
--   \Big|E_{P_n}\Big[\Big(f(X^n_t)-f(X^n_s)-\int_s^t Lf(u,X^n_u)\,du\Big)\prod_i h_i(X^n_{r_i})\Big]\Big|\le\varepsilon .
--   $$
--
--   The processes are time-discretized Markov chains whose one-step transitions combine a Gaussian-type diffusion step, a drift step, and a compound-Poisson step for the jumps of size larger than a cutoff $\rho_n\downarrow0$; they are the approximations from which a solution of the martingale problem is obtained by a compactness argument.
--
--   **Formalization Note.** $\mathbb R^d$ is `EuclideanSpace ℝ (Fin d)`, matrices are continuous linear maps with the symmetry and positivity hypotheses stated via inner products, and $Lf(t,x)$ is `EthierKurtz.levyTypeOperator a b ν f t x`.
-- source:
--   S. N. Ethier and T. G. Kurtz, Markov Processes: Characterization and Convergence, Wiley 1986, Chapter 4, Section 5 (Lemma 5.1, Theorem 5.4: existence of solutions by tightness of approximate solutions) and Chapter 8, Section 3 (Theorem 3.3, existence part for the Lévy-type operator (3.21)); D. W. Stroock, Diffusion processes associated with Lévy generators, Z. Wahrsch. verw. Gebiete 32 (1975), 209-244, Section 3

import Definitions.hex_ad.hex_e6.Def_EthierKurtz_levyTypeOperator

open MeasureTheory Filter
open scoped NNReal Topology ContDiff ENNReal BoundedContinuousFunction

theorem EthierKurtz.levy_type_chain_approximation (d : ℕ)
    (a : ℝ≥0 × EuclideanSpace ℝ (Fin d) →
      EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))
    (b : ℝ≥0 × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (ν : ℝ≥0 × EuclideanSpace ℝ (Fin d) → Measure (EuclideanSpace ℝ (Fin d)))
    (ha : Measurable a) (hb : Measurable b)
    (hbounded : ∃ M : ℝ, ∀ z, ‖a z‖ ≤ M ∧ ‖b z‖ ≤ M)
    (hsym : ∀ z u v, inner ℝ (a z u) v = inner ℝ u (a z v))
    (hpsd : ∀ z u, 0 ≤ inner ℝ u (a z u))
    (hfinite : ∀ z, Integrable (fun y : EuclideanSpace ℝ (Fin d) =>
      ‖y‖ ^ 2 / (1 + ‖y‖ ^ 2)) (ν z))
    (hsetwise : ∀ Γ : Set (EuclideanSpace ℝ (Fin d)), MeasurableSet Γ →
      Continuous (fun z => ∫ y in Γ, ‖y‖ ^ 2 / (1 + ‖y‖ ^ 2) ∂(ν z)) ∧
      ∃ M : ℝ, ∀ z, |∫ y in Γ, ‖y‖ ^ 2 / (1 + ‖y‖ ^ 2) ∂(ν z)| ≤ M)
    (μ : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure μ] :
    ∃ (Ωs : ℕ → Type) (mΩ : ∀ n, MeasurableSpace (Ωs n)),
      letI := mΩ
      ∃ (P : ∀ n, Measure (Ωs n)) (X : ∀ n, ℝ≥0 → Ωs n → EuclideanSpace ℝ (Fin d)),
        (∀ n, IsProbabilityMeasure (P n)) ∧
        (∀ n, Measurable (fun z : ℝ≥0 × Ωs n => X n z.1 z.2)) ∧
        (∀ n, Measure.map (X n 0) (P n) = μ) ∧
        (∀ n (T : ℝ≥0) (ε : ℝ), 0 < ε → ∃ R : ℝ, ∀ t : ℝ≥0, t ≤ T →
          P n {w | R < ‖X n t w‖} ≤ ENNReal.ofReal ε) ∧
        (∀ n (T : ℝ≥0) (ε : ℝ), 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ s t : ℝ≥0, s ≤ T → t ≤ T →
          dist s t ≤ δ → P n {w | ε < ‖X n t w - X n s w‖} ≤ ENNReal.ofReal ε) ∧
        (∀ f : EuclideanSpace ℝ (Fin d) → ℝ, ContDiff ℝ ∞ f → HasCompactSupport f →
          ∀ (T : ℝ≥0) (ε : ℝ), 0 < ε → ∃ n0 : ℕ, ∀ n, n0 ≤ n →
            ∀ s t : ℝ≥0, s ≤ t → t ≤ T → ∀ (k : ℕ) (r : Fin k → ℝ≥0), (∀ i, r i ≤ s) →
              ∀ h : Fin k → EuclideanSpace ℝ (Fin d) →ᵇ ℝ, (∀ i, ‖h i‖ ≤ 1) →
                |∫ w, (f (X n t w) - f (X n s w) -
                    ∫ u in (s : ℝ)..(t : ℝ),
                      EthierKurtz.levyTypeOperator a b ν f u.toNNReal (X n u.toNNReal w)) *
                    ∏ i, h i (X n (r i) w) ∂P n| ≤ ε) := by sorry
