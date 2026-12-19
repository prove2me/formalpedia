-- Prove2me | Theorems.hex_18.hex_01.Thm_ChoresWMMS_fractional_four_wmms
-- name    : ChoresWMMS.fractional_four_wmms
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T22:31:24.289922+00:00
-- url     : https://prove2.me/theorems/1801a1dd-242a-5a16-867f-f81582fce630
-- title:
--   Every instance has a fractional $4$-WMMS allocation using only items with $v_i(e)\le 2\,\mathrm{WMMS}_i$
-- statement:
--   Appendix A.2 (p. 29) works with the generalized-assignment LP
--   $$
--   \sum_{e}v_i(e)\,x_{ie}\le\alpha\,\mathrm{WMMS}_i,\qquad\sum_{i:\,v_i(e)\le\text{threshold}}x_{ie}=1,\qquad x\ge0,
--   $$
--   and argues that it is feasible *because an integral $\alpha$-WMMS allocation exists*. This lemma shows that, with eligibility threshold $2\,\mathrm{WMMS}_i$ and $\alpha=4$, the LP is feasible unconditionally, without assuming any integral allocation.
--
--   Let $I=(N,M,w,v)$ have positive weights and nonnegative costs. Then there is a fractional allocation $x=(x_{ie})_{i\in N,e\in M}$ with
--
--   1. $x_{ie}\ge0$ and $\sum_ix_{ie}=1$ for every item $e$ (every item is fully allocated);
--   2. $x_{ie}>0$ only if $v_i(e)\le2\,\mathrm{WMMS}_i$ (agents receive only items that are not too large for them);
--   3. $\sum_ev_i(e)\,x_{ie}\le4\,\mathrm{WMMS}_i$ for every agent $a_i$ (a fractional $4$-WMMS guarantee).
--
--   Rounding such a solution with the Shmoys–Tardos technique adds at most one item of cost at most $2\,\mathrm{WMMS}_i$ per agent. This gives the integral $6$-WMMS allocations of `ChoresWMMS.exists_six_wmms`.
--
--   **Formalization Note** The proof imports `ChoresWMMS.packing_dual_inequality` and `ChoresWMMS.fractional_assignment_duality`. Agents with $\mathrm{WMMS}_i=0$ have only zero costs and are handled separately.
-- source:
--   arXiv:2510.06581v2 (Constant Weighted Maximin Share Approximations for Chores), Appendix A.2, generalized-assignment LP, p. 29; Nguyen, Elbassioni, Rothe, 'Improving the Bounds on Approximating Weighted Maximin Share for Chores' (LP relaxation, Sections 3-4).

import Definitions.hex_8c.hex_90.Def_ChoresWMMS_Model

namespace ChoresWMMS

open Finset

theorem fractional_four_wmms {N M : Type} [Fintype N] [DecidableEq N] [Nonempty N] [Fintype M]
    [DecidableEq M] (I : Instance N M) (hI : I.Valid) :
    ∃ x : N → M → ℝ, (∀ i e, 0 ≤ x i e) ∧ (∀ e, ∑ i, x i e = 1) ∧
      (∀ i e, 0 < x i e → I.v i e ≤ 2 * WMMS I i) ∧
      ∀ i, ∑ e, I.v i e * x i e ≤ 4 * WMMS I i := by sorry

end ChoresWMMS
