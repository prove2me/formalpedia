-- Prove2me | Theorems.hex_25.hex_c8.Thm_DirectedGlobalMincut_Sampling_approximation_factor_general
-- name    : DirectedGlobalMincut.Sampling.approximation_factor_general
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T19:43:31.639892+00:00
-- url     : https://prove2.me/theorems/25c89096-8a38-5bf2-ba46-519f9117153b
-- title:
--   Theorem 1.1 works with any approximation factor $\alpha<3/2$: $\lambda/L+2^{-t}(n-1)<3/2$
-- statement:
--   Any approximation factor below $3/2$ suffices in the proof of Theorem 1.1.
--
--   Let $\lambda>0$ be the rooted minimum cut value and let $C$ be an $\alpha$-approximation, $\lambda\le C\le\alpha\lambda$. Set $L=C/\alpha$, and let $t$ satisfy
--   $$n\le\big(\tfrac32-\alpha\big)\,2^t ,$$
--   which for $n\ge1$ forces $\alpha<3/2$. Then
--
--   1. $L\le\lambda$, so $q=w/L$ dominates a point of $\mathcal A_r$;
--   2. $\lambda/L\le\alpha$, which is the $q$-weight of a rooted minimum cut;
--   3. $\displaystyle\frac{\lambda}{L}+2^{-t}(n-1)<\frac32$, so after $t$ rounds of Marginal Contraction the final tree $1$-respects a rooted minimum cut with probability greater than $1/2$.
--
--   The source uses Quanrud's approximation with $\alpha=5/4$ and $t=\lceil\log_2(16n)\rceil$. This statement shows that the argument only needs $\alpha<3/2$, at the cost of $t=\log_2 n+\log_2\frac{1}{3/2-\alpha}+O(1)$ rounds.
-- source:
--   Fleischmann, Li, Saranurak, Wang, Directed Global Minimum Cut in Almost-Linear Time, STOC 2027 submission #504, Section 2, proof of Theorem 1.1, p. 3: Quanrud's approximation lambda <= C <= 5 lambda/4, L = 4C/5, and 'E[X] <= lambda/L + 2^{-t}(n-1) < 3/2'; generalized to any approximation factor alpha < 3/2 with L = C/alpha; https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/504.pdf

import Mathlib

namespace DirectedGlobalMincut.Sampling

theorem approximation_factor_general (lam C α : ℝ) (hlam : 0 < lam) (hC1 : lam ≤ C)
    (hC2 : C ≤ α * lam) (n t : ℕ) (ht : (n : ℝ) ≤ (3 / 2 - α) * 2 ^ t) :
    C / α ≤ lam ∧ lam / (C / α) ≤ α ∧
      lam / (C / α) + (2 : ℝ)⁻¹ ^ t * ((n : ℝ) - 1) < 3 / 2 := by sorry

end DirectedGlobalMincut.Sampling
