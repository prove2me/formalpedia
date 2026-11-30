-- Prove2me | Theorems.hex_07.hex_e2.Thm_EthierKurtz_tid_one_dim_unique_small_oscillation
-- name    : EthierKurtz.tid_one_dim_unique_small_oscillation
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-27T14:46:58.729462+00:00
-- url     : https://prove2.me/theorems/07e2d6fe-5333-5282-867d-958f505b84bb
-- title:
--   Uniqueness for the diffusion martingale problem under small oscillation of the diffusion matrix
-- statement:
--   **Uniqueness under small oscillation of the diffusion matrix.**
--
--   This is the analytic core of the Stroock–Varadhan uniqueness theorem.
--
--   Fix $d\ge1$, an ellipticity constant $c>0$ and a bound $M$. **Claim:** there is $\varepsilon=\varepsilon(d,c,M)>0$ with the following property. Let $a:[0,\infty)\times\mathbb R^d\to L(\mathbb R^d)$ and $b:[0,\infty)\times\mathbb R^d\to\mathbb R^d$ be Borel measurable, and suppose:
--
--   1. $a(t,x)$ is symmetric and $\theta\cdot a(t,x)\theta\ge c|\theta|^2$ for all $t,x,\theta$;
--   2. $\|a(t,x)\|\le M$ and $|b(t,x)|\le M$ for all $t,x$;
--   3. there is a measurable $a_0:[0,\infty)\to L(\mathbb R^d)$, depending on time only, with
--   $$\sup_{t,x}\|a(t,x)-a_0(t)\|\le\varepsilon .$$
--
--   Then for every probability measure $\mu$, any two solutions $X,Y$ of the martingale problem for $(G_t,\mu)$ with continuous sample paths satisfy $P\circ X_t^{-1}=Q\circ Y_t^{-1}$ for all $t\ge0$.
--
--   A *solution* of the martingale problem for $(G_t,\mu)$, $G_tf=\tfrac12\sum_{ij}a_{ij}(t,\cdot)\partial_{ij}f+b(t,\cdot)\cdot\nabla f$, on a probability space $(\Omega,P)$ is a jointly measurable process $X$ with $X_0\sim\mu$ such that for all $f\in C_c^\infty(\mathbb R^d)$, $0\le s\le t$, history times $r_i\le s$ and bounded continuous $h_i$,
--   $$E\Big[\Big(f(X_t)-f(X_s)-\int_s^tG_uf(X_u)\,du\Big)\prod_ih_i(X_{r_i})\Big]=0.$$
--
--   This statement is the global small-oscillation step of Stroock–Varadhan's Chapter 7 (§7.1). The general case is then obtained by localization (`EthierKurtz.tid_one_dim_unique_of_local`).
-- source:
--   Stroock–Varadhan, Multidimensional Diffusion Processes (Springer 1979), Chapter 7, Section 7.1 (uniqueness when the oscillation of a around a time-dependent constant matrix is small, via L^p estimates for Gaussian potentials); used for Ethier–Kurtz, Markov Processes (Wiley 1986), Chapter 8, Theorem 1.7.

import Definitions.hex_1b.hex_28.Def_EthierKurtz_diffusionOperator
import Definitions.hex_af.hex_6f.Def_EthierKurtz_SolvesTimeInhomogeneousDiffusion

open MeasureTheory Filter
open scoped NNReal Topology ContDiff

namespace EthierKurtz

theorem tid_one_dim_unique_small_oscillation (d : ℕ) [NeZero d] (c M : ℝ) (hc : 0 < c) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ (a : ℝ≥0 × EuclideanSpace ℝ (Fin d) →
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
            ∀ (Ω' : Type) (m' : MeasurableSpace Ω'),
              letI : MeasurableSpace Ω' := m'
              ∀ Q : Measure Ω', IsProbabilityMeasure Q →
                ∀ Y : ℝ≥0 → Ω' → EuclideanSpace ℝ (Fin d),
                  (∀ w, Continuous (fun t => Y t w)) →
                  SolvesTimeInhomogeneousDiffusion a b μ Q Y →
                  ∀ t : ℝ≥0, Measure.map (X t) P = Measure.map (Y t) Q := by sorry
