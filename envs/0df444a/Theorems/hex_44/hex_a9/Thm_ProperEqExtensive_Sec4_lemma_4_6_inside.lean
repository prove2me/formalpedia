-- Prove2me | Theorems.hex_44.hex_a9.Thm_ProperEqExtensive_Sec4_lemma_4_6_inside
-- name    : ProperEqExtensive.Sec4.lemma_4_6_inside
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T19:50:54.537851+00:00
-- url     : https://prove2.me/theorems/44a95af3-388a-57c4-980c-cc35476664a9
-- title:
--   Lemma 4.6: $\lambda^*$ is $\varepsilon$-proper on $S^*$
-- statement:
--   Let $N,d\ge1$ and $0\le\hat\varepsilon\le\varepsilon/(8N^2d)$. Let $s\prec s'$ be two vertices in $S^*$ with minimizing sequences $\sigma,\sigma'$ (Lemma 4.5). Write $x=x^*[\sigma]$ and $y=x^*[\sigma']\ge0$, and suppose:
--
--   1. for $s$: $x\le N\lambda(s_\sigma)$, $\lambda(s_\sigma)\le x$, $\lambda(s_\sigma)/(2Nd)<\lambda(s)\le\lambda(s_\sigma)$, and $\lambda(s)/2\le\lambda^*(s)\le2\lambda(s)$;
--   2. for $s'$: the same relations with $y$, $\lambda(s_{\sigma'})$, $\lambda(s')$, $\lambda^*(s')$;
--   3. $x\le\hat\varepsilon\,y$ (the $\hat\varepsilon$-sequentially proper condition, since $\langle u,s\rangle=\langle u,s_\sigma\rangle$ and $\langle u,s'\rangle=\langle u,s_{\sigma'}\rangle$, so $u^*(\sigma)<u^*(\sigma')$).
--
--   Then
--
--   $$\lambda^*(s)\ \le\ \varepsilon\,\lambda^*(s').$$
--
--   This is the conclusion of Lemma 4.6: for all pairs of vertices $s,s'\in S^*$, the adjusted distribution $\lambda^*$ obeys the $\varepsilon$-proper best-response condition, regardless of how the free coefficients $\alpha$ are set. The proof places $\lambda^*(s)$ and $\lambda^*(s')$ in their "slots" $[x/(4N^2d),\,2x]$ and $[y/(4N^2d),\,2y]$, then uses that consecutive slots are $\varepsilon$ apart once $\hat\varepsilon\le\varepsilon/(8N^2d)$.
-- source:
--   arXiv:2602.10096v1 (The Complexity of Proper Equilibrium in Extensive-Form and Polytope Games), Lemma 4.6 and its proof, pp. 12-13 (PDF pp. 14-15).

import Mathlib

namespace ProperEqExtensive.Sec4

theorem lemma_4_6_inside (N d : ℕ) (hN : 1 ≤ N) (hd : 1 ≤ d) (ε εh : ℝ) (hεh0 : 0 ≤ εh)
    (hεε : εh ≤ ε / (8 * (N : ℝ) ^ 2 * d))
    (x lσ ls ls' y mσ ms ms' : ℝ)
    (h1 : x ≤ N * lσ) (h2 : lσ ≤ x) (hS : lσ / (2 * N * d) < ls) (h3 : ls ≤ lσ)
    (h4 : ls / 2 ≤ ls') (h5 : ls' ≤ 2 * ls)
    (g1 : y ≤ N * mσ) (g2 : mσ ≤ y) (gS : mσ / (2 * N * d) < ms) (g3 : ms ≤ mσ)
    (g4 : ms / 2 ≤ ms') (g5 : ms' ≤ 2 * ms) (hy : 0 ≤ y)
    (hxy : x ≤ εh * y) : ls' ≤ ε * ms' := by sorry

end ProperEqExtensive.Sec4
