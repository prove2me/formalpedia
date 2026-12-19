-- Prove2me | Theorems.hex_01.hex_bb.Thm_ChoresWMMS_ELB_e_lower_bound
-- name    : ChoresWMMS.ELB.e_lower_bound
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T23:01:39.913682+00:00
-- url     : https://prove2.me/theorems/01bbeaaf-40f9-55c9-a1da-b3b91912c936
-- title:
--   No allocation is better than $(e-\varepsilon)$-WMMS on $I_{t,K}$
-- statement:
--   This is the lower-bound part of Theorem 5.2 of Nguyen, Elbassioni and Rothe: the factor $2$ of Theorem 4 of the mission paper improves to $e$.
--
--   For every $\varepsilon>0$ there are integers $t\ge4$ and $K\ge1$ such that the instance $I_{t,K}$ (platform definition `ChoresWMMS_ELowerBound`) is a valid chore instance (positive weights, nonnegative additive costs) and no allocation of $I_{t,K}$ is $\beta$-WMMS for any
--   $$
--   \beta<e-\varepsilon .
--   $$
--
--   So no algorithm can guarantee a $\beta$-WMMS allocation for every chore instance when $\beta<e$, and the universal WMMS approximation factor for chores is at least $e\approx2.718$.
--
--   **Formalization Note** Agents and items of $I_{t,K}$ are both indexed by the type `Node K` $=\Sigma_{a<K}\{0,\dots,2^a-1\}$. The weights are not normalized; WMMS is scale-invariant in the weights, so this does not affect the bound.
-- source:
--   Nguyen, Elbassioni, Rothe, 'Improving the Bounds on Approximating Weighted Maximin Share for Chores', Theorem 5.2 (lower bound e) and its proof in Section 5.3, eq. (30), p. 14.

import Definitions.hex_7f.hex_01.Def_ChoresWMMS_ELowerBound

namespace ChoresWMMS.ELB

theorem e_lower_bound (ε : ℝ) (hε : 0 < ε) :
    ∃ (t K : ℕ) (_ : NeZero K), 4 ≤ t ∧ (inst t K).Valid ∧
      NoAllocationBetterThan (inst t K) (Real.exp 1 - ε) := by sorry

end ChoresWMMS.ELB
