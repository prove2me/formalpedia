-- Prove2me | Theorems.hex_1d.hex_4a.Thm_EthierKurtz_discrete_martingale_modulus
-- name    : EthierKurtz.discrete_martingale_modulus
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-27T16:09:13.466743+00:00
-- url     : https://prove2.me/theorems/1d4a56e7-89a3-4f3f-ab70-34c2d9cf5481
-- title:
--   Discrete martingale modulus via $\varepsilon$-crossings
-- statement:
--   This is a discrete-time modulus-of-continuity estimate for square-integrable martingales whose predictable quadratic variation is controlled. It is the discrete core of the proof of relative compactness in Ethier–Kurtz, Theorem 7.4.1.
--
--   Let $(\Omega,\mathcal F,P)$ be a probability space with a filtration $(\mathcal G_k)_{k\in\mathbb N}$. Let $(f_k)$ be a $(\mathcal G_k)$-martingale with $f_k\in L^2(P)$ for every $k$, and let $(a_k)$ be real random variables such that $(f_k^2-a_k)_k$ is also a martingale. Suppose there are a constant $c\ge 0$ and a function $\kappa:\Omega\to[0,\infty]$ with $\int\kappa\,dP<\infty$ such that, for every $\omega$ and all $i\le j$,
--
--   $$
--   (a_j(\omega)-a_i(\omega))^+\le c\,(j-i)+\kappa(\omega).
--   $$
--
--   Then for all integers $M,L\ge 0$, $K\ge 1$ and every $\varepsilon>0$,
--
--   $$
--   P\Big(\exists\, i\le j\le M,\ j\le i+L:\ |f_j-f_i|\ge 4\varepsilon\Big)
--   \le P\Big(\exists\, k<M:\ |f_{k+1}-f_k|\ge\varepsilon\Big)
--   +\frac{c(M+1)+\int\kappa\,dP}{K\varepsilon^2}
--   +\frac{K\big(cL+\int\kappa\,dP\big)}{\varepsilon^2}.
--   $$
--
--   The estimate controls oscillations of a martingale over short time windows by its jump sizes and its compensator alone, with no higher moments. Letting first $K\to\infty$ and then $L/M\to 0$ shows the oscillation probability is small, which is what C-tightness requires.
--
--   **Formalization Note** Probabilities are written with `P.real`, the real-valued measure, and the event sets need not be measurable. The hypothesis on $a$ is stated in $[0,\infty]$ through `ENNReal.ofReal`, so $\kappa$ need not be measurable.
-- source:
--   Ethier, Kurtz, Markov Processes: Characterization and Convergence (1986), Chapter 7, proof of Theorem 7.4.1 (relative compactness); crossing argument as in Chapter 3, Section 8

import Mathlib

set_option autoImplicit true

open MeasureTheory ProbabilityTheory Filter TopologicalSpace
open scoped ENNReal NNReal Topology BigOperators

namespace EthierKurtz

/-- Discrete-time modulus bound for a square-integrable martingale whose compensator
increments are controlled: an `ε`-crossing argument. -/
theorem discrete_martingale_modulus {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (G : Filtration ℕ mΩ)
    (f a : ℕ → Ω → ℝ) (hf : Martingale f G P)
    (hf2 : ∀ k, MemLp (f k) 2 P) (hg : Martingale (fun k ω => f k ω ^ 2 - a k ω) G P)
    (c : ℝ) (hc : 0 ≤ c) (κ : Ω → ℝ≥0∞) (hκ : ∫⁻ ω, κ ω ∂P ≠ ∞)
    (hbound : ∀ ω (i j : ℕ), i ≤ j →
      ENNReal.ofReal (a j ω - a i ω) ≤ ENNReal.ofReal (c * ((j : ℝ) - i)) + κ ω)
    (M L K : ℕ) (hK : 0 < K) (ε : ℝ) (hε : 0 < ε) :
    P.real {ω | ∃ i j : ℕ, i ≤ j ∧ j ≤ M ∧ j ≤ i + L ∧ 4 * ε ≤ |f j ω - f i ω|} ≤
      P.real {ω | ∃ k < M, ε ≤ |f (k + 1) ω - f k ω|} +
      (c * (M + 1) + (∫⁻ ω, κ ω ∂P).toReal) / (K * ε ^ 2) +
      K * (c * L + (∫⁻ ω, κ ω ∂P).toReal) / ε ^ 2 := by sorry
end EthierKurtz
