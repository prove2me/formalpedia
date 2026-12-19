-- Prove2me | Theorems.hex_21.hex_fc.Thm_ChoresWMMS_wmms_proportional_iff
-- name    : ChoresWMMS.wmms_proportional_iff
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T21:56:26.696855+00:00
-- url     : https://prove2.me/theorems/21fcceff-ff93-510d-a830-cc589111036b
-- title:
--   $\mathrm{WMMS}_i=\frac{w_i v_i(M)}{\sum_l w_l}$ iff some partition is exactly proportional for $a_i$
-- statement:
--   Definition 2 (p. 7) requires a canonical instance to be **Proportional**: $\mathrm{WMMS}_i=w_i$ for every agent, where $\sum_jw_j=1$ and $v_i(M)=1$. In general units, this is the statement that $\mathrm{WMMS}_i$ equals its proportional lower bound $w_i\,v_i(M)/\sum_jw_j$ (Section 2.1, p. 5). The step $I_1\to I_2$ of Appendix A.1 (pp. 26–27) achieves it by adding compensating items until some partition is exactly proportional. This lemma shows that exact proportional partitions are the only way to achieve it.
--
--   Let $I=(N,M,w,v)$ have positive weights and fix an agent $a_i$. Then
--   $$
--   \mathrm{WMMS}_i=\frac{w_i\,v_i(M)}{\sum_{l}w_l}
--   $$
--   if and only if there is an allocation $A=(A_1,\dots,A_n)$ with
--   $$
--   v_i(A_j)=\frac{w_j\,v_i(M)}{\sum_lw_l}\qquad\text{for every agent }a_j.
--   $$
--
--   In particular, an instance is proportional in the sense of Definition 2 exactly when every agent $a_i$ can split the items into bundles whose costs, in her eyes, are exactly proportional to the weights. When this holds, every WMMS-defining partition of $a_i$ is exactly proportional.
--
--   **Formalization Note** No sign condition on the costs is needed.
-- source:
--   arXiv:2510.06581v2 (Constant Weighted Maximin Share Approximations for Chores), Definition 2 (Proportional: WMMS_i = w_i), p. 7; Section 2.1 (WMMS_i >= w_i v_i(M)), p. 5; Appendix A.1, step I1 -> I2 (WMMS_i(I2) = w_i v'_i(M')/sum_j w_j), pp. 26-27.

import Definitions.hex_8c.hex_90.Def_ChoresWMMS_Model

namespace ChoresWMMS

open Finset

theorem wmms_proportional_iff {N M : Type} [Fintype N] [DecidableEq N] [Nonempty N] [Fintype M]
    [DecidableEq M] (I : Instance N M) (hpos : ∀ j, 0 < I.w j) (i : N) :
    WMMS I i = I.w i * I.cost i univ / ∑ j, I.w j ↔
      ∃ A : M → N, ∀ j, I.cost i (bundle A j) = I.w j * I.cost i univ / ∑ l, I.w l := by sorry

end ChoresWMMS
