-- Prove2me | Theorems.hex_42.hex_e2.Thm_ProperEqExtensive_Sec4_alpha_choice_admissible
-- name    : ProperEqExtensive.Sec4.alpha_choice_admissible
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T19:39:23.363+00:00
-- url     : https://prove2.me/theorems/42e20599-2a1b-589c-aa48-9fe3db54ac35
-- title:
--   Theorem 4.2 proof: $\alpha(s)=t-\lambda(s)$ is admissible and gives $\lambda^*(s)=t>0$
-- statement:
--   Let $N,d\ge1$, $0<\varepsilon\le1$ and $k\in\mathbb N$. Let $x=x^*[\sigma^*]>0$ and $\ell_\sigma=\lambda(s_{\sigma^*})$ with $x\le N\ell_\sigma$. Let $\ell_s=\lambda(s)$ satisfy
--
--   $$0\le\ell_s\le\bar\lambda(s)=\frac{\ell_\sigma}{2Nd}\qquad\text{(Lemma 4.5)}.$$
--
--   Put $t=\frac{x}{4N^2d}\varepsilon^k$ and $\alpha=t-\ell_s$. Then
--
--   $$|\alpha|\le\bar\lambda(s)\qquad\text{and}\qquad\lambda^*(s)=\ell_s+\alpha=t>0 .$$
--
--   This justifies the step in the proof of Theorem 4.2 that, for $s\notin S^*$, "the probability $\lambda^*(s)$ can be set to any value $t\in[0,\bar\lambda(s)]$, by picking $\alpha(s)=t-\lambda(s)$". It does so for the specific value $t=\frac{x^*[\sigma^*]}{4N^2d}\varepsilon^{N(s)}$ chosen at the end of Lemma 4.6's proof, with the exponent $+N(s)$. The constraint $|\alpha(s)|\le\bar\lambda(s)$ is the one imposed when $\lambda^*$ was defined, and the resulting probability is strictly positive, as full support requires.
-- source:
--   arXiv:2602.10096v1 (The Complexity of Proper Equilibrium in Extensive-Form and Polytope Games), proof of Theorem 4.2 ("λ*(s) can be set to any value t ∈ [0, λ̄(s)], by picking α(s) = t − λ(s)"), p. 12, and the final paragraph of the proof of Lemma 4.6, p. 13 (PDF pp. 14-15).

import Mathlib

namespace ProperEqExtensive.Sec4

theorem alpha_choice_admissible (N d k : ℕ) (hN : 1 ≤ N) (hd : 1 ≤ d) (ε : ℝ) (hε0 : 0 < ε)
    (hε1 : ε ≤ 1) (x lσ ls : ℝ) (hx : 0 < x) (hxl : x ≤ N * lσ) (hls0 : 0 ≤ ls)
    (hls : ls ≤ lσ / (2 * N * d)) :
    |x / (4 * (N : ℝ) ^ 2 * d) * ε ^ k - ls| ≤ lσ / (2 * N * d) ∧
      0 < ls + (x / (4 * (N : ℝ) ^ 2 * d) * ε ^ k - ls) := by sorry

end ProperEqExtensive.Sec4
