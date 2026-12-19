-- Prove2me | Theorems.hex_1e.hex_d7.Thm_PriorAgnosticAgg_RegGen_average_profile_convex
-- name    : PriorAgnosticAgg.RegGen_average_profile_convex
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T13:35:13.859462+00:00
-- url     : https://prove2.me/theorems/1ed726ca-3210-5146-ba44-96a3595621c0
-- title:
--   Convexity criterion: band + convex $x\,h(x)$ implies $h((x_1+x_2)/2)$ is minimax
-- statement:
--   **A convexity criterion for aggregators that depend only on the average.** Let $R_{\mathrm{Gen}}(f)$ be the worst-case expected squared regret of an aggregation function $f$ over all binary-state information structures (Section 4.2). Its minimax value is $\tfrac14$ (Corollary 4.2).
--
--   Let $h:\mathbb R\to\mathbb R$ be measurable, and suppose that on $[0,1]$:
--
--   1. $0\le h(x)\le 1$;
--   2. $h$ satisfies the diagonal band $\bigl(h(x)-x\bigr)^2\le\bigl(x-\tfrac12\bigr)^2$;
--   3. both $x\mapsto x\,h(x)$ and $x\mapsto(1-x)\bigl(1-h(x)\bigr)$ are convex on $[0,1]$.
--
--   Then the aggregator $f(x_1,x_2)=h\bigl(\tfrac{x_1+x_2}2\bigr)$ is minimax:
--   $$R_{\mathrm{Gen}}(f)=\tfrac14 .$$
--
--   Condition 2 is necessary for every minimax aggregator, but it is not sufficient on its own. The convexity conditions 3 supply the missing off-diagonal control. The criterion applies to non-polynomial profiles, for example the shrunk pools $A^k/(A^k+(1-A)^k)$ with $0\le k\le1$.
-- source:
--   arXiv:2604.24517v2, Section 4.2 and Corollary 4.2 (p. 18-19): general information structures, minimax value 1/4

import Mathlib
import Definitions.hex_41.hex_36.Def_PriorAgnosticAgg_InfoClasses
universe u

namespace PriorAgnosticAgg
theorem RegGen_average_profile_convex (h : ℝ → ℝ) (hm : Measurable h)
    (h01 : ∀ x ∈ Set.Icc (0:ℝ) 1, 0 ≤ h x ∧ h x ≤ 1)
    (hband : ∀ x ∈ Set.Icc (0:ℝ) 1, (h x - x) ^ 2 ≤ (x - 1 / 2) ^ 2)
    (hc0 : ConvexOn ℝ (Set.Icc (0:ℝ) 1) (fun x => x * h x))
    (hc1 : ConvexOn ℝ (Set.Icc (0:ℝ) 1) (fun x => (1 - x) * (1 - h x))) :
    RegGen.{u} (fun x₁ x₂ => h ((x₁ + x₂) / 2)) = ((1 / 4 : ℝ) : EReal) := by sorry
end PriorAgnosticAgg
