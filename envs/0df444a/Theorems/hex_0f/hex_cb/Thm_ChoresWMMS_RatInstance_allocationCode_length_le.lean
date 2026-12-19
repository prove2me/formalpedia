-- Prove2me | Theorems.hex_0f.hex_cb.Thm_ChoresWMMS_RatInstance_allocationCode_length_le
-- name    : ChoresWMMS.RatInstance.allocationCode_length_le
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T01:14:41.930519+00:00
-- url     : https://prove2.me/theorems/0fcb4946-8f9f-536d-82af-834b071c21cd
-- title:
--   $|\mathrm{code}(A)|\le m(2n+1)\le|\langle I\rangle|$ and $3nm\le|\langle I\rangle|$
-- statement:
--   The output of Theorem 2's algorithm is no longer than its input.
--
--   Let $I$ be a rational instance with $n$ agents and $m$ items, and let $A$ be any allocation of the items to the agents. Then
--
--   1. $|\mathrm{code}(A)|\le m\,(2n+1)$;
--   2. $3nm\le|\langle I\rangle|$;
--   3. consequently $|\mathrm{code}(A)|\le|\langle I\rangle|$.
--
--   Here $\mathrm{code}(A)$ is `allocationCode A`, listing the owner of each item in `encNat` code, and $\langle I\rangle$ is `RatInstance.code`.
--
--   Theorem 2 asks for a polynomial-time machine whose output is $\mathrm{code}(A)$ for a $(2\alpha+\epsilon)$-WMMS allocation $A$. This lemma shows that writing the output costs at most linear time in the input length. It also shows that $n$ and $m$ are themselves bounded by the input length, so running times polynomial in $n$ and $m$ are polynomial in the input.
-- source:
--   arXiv:2510.06581v2, Theorem 2 (p. 8): output of the polynomial-time algorithm; encoding fixed in the platform definition ChoresWMMS_Complexity.

import Definitions.hex_21.hex_44.Def_ChoresWMMS_Complexity

namespace ChoresWMMS.RatInstance

theorem allocationCode_length_le (I : RatInstance) (A : Fin I.m → Fin (I.nPred + 1)) :
    (allocationCode A).length ≤ I.m * (2 * (I.nPred + 1) + 1) ∧
    3 * ((I.nPred + 1) * I.m) ≤ I.code.length ∧
    (allocationCode A).length ≤ I.code.length := by sorry

end ChoresWMMS.RatInstance
