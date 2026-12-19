-- Prove2me | Theorems.hex_16.hex_91.Thm_ProperEqExtensive_Sec4_anchors_sorted
-- name    : ProperEqExtensive.Sec4.anchors_sorted
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T19:48:53.66951+00:00
-- url     : https://prove2.me/theorems/16910b7c-b2ee-5f8d-b8ff-fa33b124a541
-- title:
--   Lemma 4.5 proof: anchors are sorted, $s_\sigma\prec s_{\sigma'}\Rightarrow\lambda(s_\sigma)<\lambda(s_{\sigma'})$
-- statement:
--   Let $N\ge1$ and $\hat\varepsilon<1/N$. Let $\sigma,\sigma'$ be sequences with masses $x^*[\sigma]$ and $x^*[\sigma']>0$, and anchor probabilities $\lambda(s_\sigma)$ and $\lambda(s_{\sigma'})$. Suppose:
--
--   1. $\lambda(s_\sigma)\le x^*[\sigma]$ (Lemma 4.3, item 1);
--   2. $x^*[\sigma]\le\hat\varepsilon\,x^*[\sigma']$ (the $\hat\varepsilon$-sequentially proper condition, applicable because $s_\sigma\prec s_{\sigma'}$, i.e. $u^*(\sigma)<u^*(\sigma')$ by Lemma 4.3(3));
--   3. $\lambda(s_{\sigma'})\ge x^*[\sigma']/N$ (Lemma 4.3, item 1).
--
--   Then
--
--   $$\lambda(s_\sigma)<\lambda(s_{\sigma'}).$$
--
--   This is the first step of the proof of Lemma 4.5: "for $\hat\varepsilon<1/N$, the $s_\sigma$s are correctly sorted in the sense that if $s_\sigma\prec s_{\sigma'}$ then $\lambda(s_\sigma)<\lambda(s_{\sigma'})$. Thus, the minimizer of $\lambda(s_\sigma)$ is also a minimizer of utility."
-- source:
--   arXiv:2602.10096v1 (The Complexity of Proper Equilibrium in Extensive-Form and Polytope Games), proof of Lemma 4.5, first sentence, p. 12 (PDF p. 14).

import Mathlib

namespace ProperEqExtensive.Sec4

theorem anchors_sorted (N : ℕ) (hN : 1 ≤ N) (εh xσ xσ' lσ lσ' : ℝ) (hεh : εh < 1 / (N : ℝ))
    (hx' : 0 < xσ') (h1 : lσ ≤ xσ) (h2 : xσ ≤ εh * xσ') (h3 : xσ' / N ≤ lσ') : lσ < lσ' := by sorry

end ProperEqExtensive.Sec4
