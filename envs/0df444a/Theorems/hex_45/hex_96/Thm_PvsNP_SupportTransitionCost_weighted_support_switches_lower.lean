-- Prove2me | Theorems.hex_45.hex_96.Thm_PvsNP_SupportTransitionCost_weighted_support_switches_lower
-- name    : PvsNP.SupportTransitionCost.weighted_support_switches_lower
-- status  : Proved
-- author  : @Jie Luo
-- created : 2026-11-27T18:09:23.232715+00:00
-- url     : https://prove2.me/theorems/4596f931-5ad0-45e0-b786-4988e59fa436
-- title:
--   Weighted projection changes in a full Boolean traversal
-- statement:
--   Suppose a list covers all Boolean assignments. Each labeled coordinate set incurs its weight whenever a consecutive pair changes on that set. The total cost is at least the sum over labels of the weight times one less than the number of assignments to the set. Overlaps and transitions changing several coordinates are allowed.
-- source:
--   Exact support-projection charge for consecutive-address traversal.

import Mathlib

theorem PvsNP.SupportTransitionCost.weighted_support_switches_lower {Index Label : Type*} [DecidableEq Index]
    (visits : List (Index → Bool)) (covers : ∀ x, x ∈ visits)
    (labels : Finset Label) (support : Label → Finset Index) (weight : Label → ℕ) :
    (∑ label ∈ labels, weight label * (2 ^ (support label).card - 1)) ≤
      ((visits.zip visits.tail).map (fun pair =>
        ∑ label ∈ labels, weight label * (if ∀ i ∈ support label, pair.1 i = pair.2 i
          then 0 else 1))).sum := by sorry
