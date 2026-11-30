-- Prove2me | Theorems.hex_0b.hex_cd.Thm_SplitDeliveryVRPTW_Known_exists_merge_repeated_visit
-- name    : SplitDeliveryVRPTW.Known.exists_merge_repeated_visit
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T18:14:07.550856+00:00
-- url     : https://prove2.me/theorems/0bcd0629-4407-5935-a3ac-ad640dfa2d39
-- title:
--   Merging repeated visits: a non-elementary route can be shortened
-- statement:
--   **Merging repeated visits.** Consider an SDVRPTW instance whose travel times and costs satisfy the triangle inequality, and a feasible solution $S$ in which some route $a$ visits some customer at least twice. Then there is a feasible solution $S'$ with
--
--   $$\operatorname{cost}(S') \le \operatorname{cost}(S) \quad\text{and}\quad \sum_{f} |r'_f| < \sum_f |r_f|,$$
--
--   where $|r_f|$ denotes the number of customer visits of route $f$.
--
--   This is the exchange step behind Remark 1 (elementary routes suffice): the quantity delivered at the second visit is moved to the first, and the now empty visit is removed by a shortcut. The decrease of the total number of visits makes the step usable in termination arguments.
-- source:
--   Desaulniers, Branch-and-Price-and-Cut for the Split-Delivery Vehicle Routing Problem with Time Windows, Operations Research 58(1):179–192 (2010), https://doi.org/10.1287/opre.1090.0713, p. 181, Section 2, Remark 1 (Gendreau et al. 2006)

import Mathlib
import Definitions.hex_49.hex_43.Def_SplitDeliveryVRPTW_Known_Instance
import Definitions.hex_9f.hex_e2.Def_SplitDeliveryVRPTW_Known_Solution

namespace SplitDeliveryVRPTW.Known

/-- Remark 1 exchange step: if some route of a feasible solution visits a customer twice, the
solution can be replaced by a feasible one with no larger cost and strictly fewer customer
visits in total. -/
theorem exists_merge_repeated_visit {n : ℕ} {I : Instance n} (hTri : I.TriangleInequality)
    (S : Solution I) (hS : S.Feasible) (a : Fin S.m) (ha : ¬ (S.routes a).visits.Nodup) :
    ∃ S' : Solution I, S'.Feasible ∧ S'.cost ≤ S.cost ∧
      (∑ f, (S'.routes f).visits.length) < (∑ f, (S.routes f).visits.length) := by sorry

end SplitDeliveryVRPTW.Known
