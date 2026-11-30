-- Prove2me | Theorems.hex_10.hex_78.Thm_CapacitatedInventory_Discounted_theorem_6
-- name    : CapacitatedInventory.Discounted.theorem_6
-- status  : Proved
-- author  : @naimengye
-- created : 2026-11-25T18:33:45.958223+00:00
-- url     : https://prove2.me/theorems/10786627-144b-47f5-a08a-8fe87c13886e
-- title:
--   Theorem 6 — $y_\infty^*(b)$ is monotone in the capacity (corrected: nonincreasing, printed nondecreasing)
-- statement:
--   Throughout, $b>0$ is the production capacity, $c\ge 0$ the unit order cost, $0<\alpha<1$ the discount factor, $G$ the one-period expected cost of the post-order inventory level, and the demands $D_0, D_1, \dots$ are i.i.d. copies of a nonnegative demand $D$ with a density. The standing assumptions are Assumptions 1–3 of the paper: $G(y)\to\infty$ and $cy+G(y)\to\infty$ as $|y|\to\infty$; $G$ is $C^1$, nonnegative and convex; $G(y)=O(|y|^p)$ for a positive integer $p$; and $D$ has finite moments of all orders up to $p$.
--
--   Write $y_\infty^*(b)$ for the infinite-horizon critical number computed with capacity $b$, all other data fixed. As a function of $b>0$, $y_\infty^*(b)$ is nonincreasing:
--   $$0<b_1\le b_2\ \Longrightarrow\ y_\infty^*(b_1)\ge y_\infty^*(b_2).$$
--
--   A larger capacity lets the policy catch up faster after high demand, so less safety stock is needed. This is the infinite-horizon counterpart of Theorem 3(b).
--
--   Differences from the source:
--   - correction: 'As a function of b, y_∞*(b) is nondecreasing' → y_∞*(b) is nonincreasing on b > 0 (AntitoneOn on (0, ∞)); reason: the printed proof, 'Follows from Theorems 3(b) and 4(c)', gives y_n*(b_1) ≥ y_n*(b_2) for b_1 < b_2 and y_n* → y_∞*, hence y_∞*(b_1) ≥ y_∞*(b_2); the printed direction together with the proved one would force y_∞* to be constant in b
-- source:
--   Federgruen & Zipkin (1986), An Inventory Model with Limited Production Capacity and Uncertain Demands II. The Discounted-Cost Criterion, Math. Oper. Res. 11(2) 208-215, doi:10.1287/moor.11.2.208 (published version), p. 213 (PDF p. 6), Theorem 6 (printed 'nondecreasing') and its proof

import Mathlib
import Definitions.hex_71.hex_b0.Def_CapacitatedInventory_Discounted_InfiniteHorizon

namespace CapacitatedInventory.Discounted

/-- **Theorem 6** (Federgruen–Zipkin 1986, p. 213), corrected direction: as a function of the
capacity `b > 0`, the infinite-horizon critical number `y_∞*(b)` is nonincreasing (printed:
"nondecreasing"; the proof, from Theorems 3(b) and 4(c), gives `y_∞*(b₁) ≥ y_∞*(b₂)` for
`b₁ < b₂`). -/
theorem theorem_6 (M : Data) (hM : M.Standing) :
    AntitoneOn (fun b => yInfStar M b) (Set.Ioi 0) := by sorry

end CapacitatedInventory.Discounted
