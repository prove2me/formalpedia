-- Prove2me | Theorems.hex_3e.hex_2e.Thm_SplitDeliveryVRPTW_Known_exists_optimal_elementary_no_shared_pair
-- name    : SplitDeliveryVRPTW.Known.exists_optimal_elementary_no_shared_pair
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T18:14:09.221601+00:00
-- url     : https://prove2.me/theorems/3e2e2000-6a0b-4113-94e4-84451ff83461
-- title:
--   Some optimal solution is elementary and has no two routes sharing two customers
-- statement:
--   Let an SDVRPTW instance have travel times and costs satisfying the triangle inequality, and suppose it admits a feasible solution. Then there is an optimal solution $S$ such that, simultaneously,
--
--   1. every route of $S$ is elementary (visits each customer at most once), and
--   2. no two distinct routes of $S$ have two distinct customers in common: if routes $a \ne b$ both visit customers $i$ and $j$, then $i = j$.
--
--   This combines Remark 1 and Theorem 1 of the paper in a single optimal solution, which is what Corollaries 1 and 2 need: both properties are used together to bound the number of traversals of customer arcs.
-- source:
--   Desaulniers, Branch-and-Price-and-Cut for the Split-Delivery Vehicle Routing Problem with Time Windows, Operations Research 58(1):179–192 (2010), https://doi.org/10.1287/opre.1090.0713, p. 181, Section 2, Remark 1 and Theorem 1 (combined, as used for Corollaries 1 and 2)

import Mathlib
import Definitions.hex_49.hex_43.Def_SplitDeliveryVRPTW_Known_Instance
import Definitions.hex_9f.hex_e2.Def_SplitDeliveryVRPTW_Known_Solution

namespace SplitDeliveryVRPTW.Known

/-- Remark 1 and Theorem 1 simultaneously: some optimal solution has only elementary routes and no
two distinct routes visiting two distinct common customers. -/
theorem exists_optimal_elementary_no_shared_pair {n : ℕ} (I : Instance n)
    (hTri : I.TriangleInequality) (hFeas : ∃ S : Solution I, S.Feasible) :
    ∃ S : Solution I, S.IsOptimal ∧ (∀ f, (S.routes f).visits.Nodup) ∧
      ∀ a b : Fin S.m, a ≠ b → ∀ i j : Fin n,
        i ∈ (S.routes a).visits → i ∈ (S.routes b).visits →
        j ∈ (S.routes a).visits → j ∈ (S.routes b).visits → i = j := by sorry

end SplitDeliveryVRPTW.Known
