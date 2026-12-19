-- Prove2me | Theorems.hex_3e.hex_ab.Thm_ProperEqExtensive_Sec4_collect_terms_bound
-- name    : ProperEqExtensive.Sec4.collect_terms_bound
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T19:35:05.562742+00:00
-- url     : https://prove2.me/theorems/3eabde43-a5ae-5fb0-8999-7b7e4b8bba2e
-- title:
--   Theorem 4.2 proof: adjustments keep $\lambda(s)/2\le\lambda^*(s)\le2\lambda(s)$
-- statement:
--   Let $N,d\ge1$ and $L\ge0$. Let $I$ be a finite index set with $|I|\le N$, and let $\alpha_i,c_i$ ($i\in I$) be reals with
--
--   $$|\alpha_i|\le\frac{L}{2Nd},\qquad |c_i|\le d .$$
--
--   Then
--
--   $$\frac L2\ \le\ L-\sum_{i\in I}\alpha_i c_i\ \le\ 2L .$$
--
--   This is the "collecting like terms" step in the proof of Theorem 4.2, just before Lemma 4.6. The adjusted distribution is $\lambda^*=\lambda+\sum_{s\notin S^*}\alpha(s)\bigl(\mathbf 1(s)-\sum_{s_\sigma\in B_s}c(s,\sigma)\mathbf 1(s_\sigma)\bigr)$. It changes the probability $L=\lambda(s)$ of an anchor vertex $s\in S^*$ only through terms $\alpha(s')c(s',\sigma)$, with:
--
--   1. $|c(s',\sigma)|\le d$, by Lemma 4.4;
--   2. $|\alpha(s')|\le\bar\lambda(s')\le\lambda(s)/(2Nd)$, since $s\in B_{s'}$;
--   3. at most $N$ such terms.
--
--   Hence $\lambda(s)/2\le\lambda^*(s)\le2\lambda(s)$ for all $s\in S^*$.
-- source:
--   arXiv:2602.10096v1 (The Complexity of Proper Equilibrium in Extensive-Form and Polytope Games), proof of Theorem 4.2, paragraph defining λ* = λ + Σ α(s)(1(s) − Σ c(s,σ)1(s_σ)) ("by collecting like terms, we have λ(s)/2 ≤ λ*(s) ≤ 2λ(s) for all s ∈ S*"), p. 12 (PDF p. 14).

import Mathlib

namespace ProperEqExtensive.Sec4

theorem collect_terms_bound {β : Type} (I : Finset β) (N d : ℕ) (hN : 1 ≤ N) (hd : 1 ≤ d)
    (hI : I.card ≤ N) (L : ℝ) (hL : 0 ≤ L) (α c : β → ℝ)
    (hα : ∀ i ∈ I, |α i| ≤ L / (2 * N * d)) (hc : ∀ i ∈ I, |c i| ≤ d) :
    L / 2 ≤ L - ∑ i ∈ I, α i * c i ∧ L - ∑ i ∈ I, α i * c i ≤ 2 * L := by sorry

end ProperEqExtensive.Sec4
