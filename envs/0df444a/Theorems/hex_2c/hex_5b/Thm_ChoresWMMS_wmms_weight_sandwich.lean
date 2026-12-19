-- Prove2me | Theorems.hex_2c.hex_5b.Thm_ChoresWMMS_wmms_weight_sandwich
-- name    : ChoresWMMS.wmms_weight_sandwich
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T21:53:27.481828+00:00
-- url     : https://prove2.me/theorems/2c5bed90-5ccb-52a0-ae13-4a8937d3f323
-- title:
--   $w\le w'\le c\,w$ implies $\frac{\mathrm{WMMS}_i}{c\,w_i}\le\frac{\mathrm{WMMS}'_i}{w'_i}\le\frac{\mathrm{WMMS}_i}{w_i}$
-- statement:
--   In the first step $I\to I_1$ of the reduction to canonical instances (Appendix A.1, p. 26, Claim 9), every weight is rounded up to a power of $2$, so $w_j\le w'_j<2w_j$. Section 3 (p. 8) remarks that enforcing normalized weights "results in a factor-2 loss". This lemma gives the two-sided form of that loss for the normalized share $\mathrm{WMMS}_i/w_i$ (the optimal unfairness ratio of agent $a_i$), for any factor $c$.
--
--   Let $I=(N,M,w,v)$ and $I'=(N,M,w',v)$ have the same costs, where $w$ is positive and
--   $$
--   w_j\le w'_j\le c\,w_j\qquad\text{for all agents }a_j.
--   $$
--   If agent $a_i$'s costs are nonnegative, then
--   $$
--   \frac{\mathrm{WMMS}_i(I)}{c\,w_i}\ \le\ \frac{\mathrm{WMMS}_i(I')}{w'_i}\ \le\ \frac{\mathrm{WMMS}_i(I)}{w_i}.
--   $$
--
--   Raising the weights can only lower the optimal unfairness ratio, and by at most the factor $c$. With $c=2$ and $w'_i<2w_i$, the right inequality gives Claim 9's $\mathrm{WMMS}_i(I_1)\le2\,\mathrm{WMMS}_i(I)$. The left inequality shows that the normalized share cannot drop by more than a factor $2$.
-- source:
--   arXiv:2510.06581v2 (Constant Weighted Maximin Share Approximations for Chores), Appendix A.1, step I -> I1 and Claim 9 ('WMMS_i(I1) <= 2 WMMS_i(I)'), p. 26; Section 3, p. 8 ('enforcing either the normalized weights or normalized valuations properties results in a factor-2 loss').

import Definitions.hex_8c.hex_90.Def_ChoresWMMS_Model

namespace ChoresWMMS

open Finset

theorem wmms_weight_sandwich {N M : Type} [Fintype N] [DecidableEq N] [Nonempty N] [Fintype M]
    [DecidableEq M] (I I' : Instance N M) (hv : I'.v = I.v) (hpos : ∀ j, 0 < I.w j)
    (c : ℝ) (hle : ∀ j, I.w j ≤ I'.w j) (hge : ∀ j, I'.w j ≤ c * I.w j) (i : N)
    (hnn : ∀ e, 0 ≤ I.v i e) :
    WMMS I i / (c * I.w i) ≤ WMMS I' i / I'.w i ∧ WMMS I' i / I'.w i ≤ WMMS I i / I.w i := by sorry

end ChoresWMMS
