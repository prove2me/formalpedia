-- Prove2me | Theorems.hex_05.hex_40.Thm_ChoresWMMS_wmms_cost_sandwich
-- name    : ChoresWMMS.wmms_cost_sandwich
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T21:30:18.886807+00:00
-- url     : https://prove2.me/theorems/05409a5f-3ab4-51e3-b6ab-bfd44de35c94
-- title:
--   Rescaling costs: $v'\le v\le c\,v'$ implies $\mathrm{WMMS}_i(I')\le\mathrm{WMMS}_i(I)\le c\,\mathrm{WMMS}_i(I')$
-- statement:
--   This is the cost-side counterpart of the weight-rounding bound of Claim 9. It quantifies the remark in Section 3 (p. 8) that "enforcing either the normalized weights or normalized valuations properties results in a factor-2 loss". The valuation half of that loss is the step $I_3\to I_4$ of Appendix A.1 (p. 27), where every cost is rounded down to a power-of-$\frac12$ fraction of $w_1$, so that $\frac12v_i(e)<v'_i(e)\le v_i(e)$.
--
--   Let $I=(N,M,w,v)$ and $I'=(N,M,w,v')$ have the same positive weights. Fix an agent $a_i$ and a constant $c\ge0$, and suppose that for every item $e$
--   $$
--   v'_i(e)\le v_i(e)\le c\,v'_i(e).
--   $$
--   Then
--   $$
--   \mathrm{WMMS}_i(I')\le\mathrm{WMMS}_i(I)\le c\,\mathrm{WMMS}_i(I').
--   $$
--
--   With $c=2$ this is the statement that rounding the costs down by less than a factor $2$ lowers each agent's WMMS by less than a factor $2$. The paper avoids even this loss by adding compensating items (Claim 12). The lemma also shows that WMMS is monotone in each agent's own costs.
--
--   **Formalization Note** Only agent $a_i$'s costs are compared. The other agents' costs play no role in $\mathrm{WMMS}_i$.
-- source:
--   arXiv:2510.06581v2 (Constant Weighted Maximin Share Approximations for Chores), Section 3, p. 8: 'enforcing either the normalized weights or normalized valuations properties results in a factor-2 loss'; Appendix A.1, step I3 -> I4, p. 27 ('1/2 v_i(e) < v'_i(e) <= v_i(e)').

import Definitions.hex_8c.hex_90.Def_ChoresWMMS_Model

namespace ChoresWMMS

open Finset

theorem wmms_cost_sandwich {N M : Type} [Fintype N] [DecidableEq N] [Nonempty N] [Fintype M]
    [DecidableEq M] (I I' : Instance N M) (hw : I'.w = I.w) (hpos : ∀ j, 0 < I.w j)
    (i : N) (c : ℝ) (hc : 0 ≤ c) (hle : ∀ e, I'.v i e ≤ I.v i e)
    (hge : ∀ e, I.v i e ≤ c * I'.v i e) :
    WMMS I' i ≤ WMMS I i ∧ WMMS I i ≤ c * WMMS I' i := by sorry

end ChoresWMMS
