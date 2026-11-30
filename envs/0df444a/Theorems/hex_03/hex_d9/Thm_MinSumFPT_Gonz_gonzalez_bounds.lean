-- Prove2me | Theorems.hex_03.hex_d9.Thm_MinSumFPT_Gonz_gonzalez_bounds
-- name    : MinSumFPT.Gonz.gonzalez_bounds
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T10:20:05.895132+00:00
-- url     : https://prove2.me/theorems/03d931a7-24d2-5263-8201-6ec56daac328
-- title:
--   Farthest-first centers: $2r \le \mathrm{cost}$, $\sum_p d(p,M_0)\le nr$, $\mathrm{OPT}\le 2n^2r$
-- statement:
--   Let $d$ be a pseudometric on the points $\{0,\dots,n-1\}$, let $k \ge 1$, and let $c_0, c_1, \dots, c_k$ be a farthest-first (Gonzalez) sequence of centers: for every $t<k$, the center $c_{t+1}$ maximizes $\mathrm{md}(t,p)=\min_{s\le t} d(p,c_s)$ over all points $p$. Let $r = \min_{s<k} d(c_k,c_s)$ be the Gonzalez radius and $M_0=\{c_0,\dots,c_{k-1}\}$. Then:
--
--   1. $r \ge 0$;
--   2. every clustering $\sigma$ of the points into $k$ clusters has min-sum cost at least $2r$: $\mathrm{cost}(\sigma) \ge 2r$;
--   3. $\displaystyle\sum_{p} d(p, M_0) \le n\, r$;
--   4. the optimal $k$-min-sum cost satisfies $\mathrm{OPT}_k \le 2 n^2 r$;
--   5. every nearest-center labelling $\sigma$ (with $d(p, c_{\sigma(p)}) = d(p,M_0)$ for all $p$) satisfies
--   $$
--   \mathrm{cost}(\sigma) \le 2n \sum_p d(p, M_0).
--   $$
--
--   Costs count ordered pairs, $\mathrm{cost}(\sigma)=\sum_{i}\sum_{x,y\in C_i} d(x,y)$. The facts give a crude initial solution for Stage 1 of the min-sum clustering algorithm (the set $M_0$ with $\sum_p d(p,m_p) \le c\cdot\mathrm{OPT}$, $c \le n^2$, needed by Lemma 11) and a range $[2r, 2n^2r]$ for guessing $\mathrm{OPT}$; when $r=0$ the nearest-center labelling is optimal.
-- source:
--   Karthik C. S.–Lee–Rabani–Schwiegelshohn–Zhou, A Fixed Parameter Sublinear Time Approximation Scheme for Metric Min-Sum Clustering, arXiv:2610.15148, §2.2–2.3 (initial solution M with Σ_p d(p,m_p) ≤ c·OPT, c ≤ n², used by Lemma 11 and Theorem 5); Gonzalez, Clustering to minimize the maximum intercluster distance, TCS 38 (1985) (farthest-first traversal)

import Mathlib
import Definitions.hex_20.hex_92.Def_MinSumClust_IsMetric
import Definitions.hex_d2.hex_07.Def_MinSumFPT_labCost
import Definitions.hex_9d.hex_55.Def_MinSumFPT_wSum
import Definitions.hex_e3.hex_d9.Def_MinSumFPT_Gonz

namespace MinSumFPT.Gonz

theorem gonzalez_bounds {n k : ℕ} (d : Fin n → Fin n → ℝ) (hd : MinSumClust.IsPseudometric d)
    (c : ℕ → Fin n) (hk : 1 ≤ k) (hff : FF d c k) :
    0 ≤ rad d c k ∧ (∀ σ : Fin n → Fin k, 2 * rad d c k ≤ labCost d σ) ∧
    ∑ p, distToSet d (cset c k) (cset_nonempty c hk) p ≤ n * rad d c k ∧
    optCost d k ≤ 2 * (n : ℝ) ^ 2 * rad d c k ∧
    (∀ σ : Fin n → Fin k, (∀ p, d p (c (σ p)) = md d c (k-1) p) →
      labCost d σ ≤ 2 * n * ∑ p, md d c (k-1) p) := by sorry

end MinSumFPT.Gonz
