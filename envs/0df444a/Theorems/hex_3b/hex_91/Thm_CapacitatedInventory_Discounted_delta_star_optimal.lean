-- Prove2me | Theorems.hex_3b.hex_91.Thm_CapacitatedInventory_Discounted_delta_star_optimal
-- name    : CapacitatedInventory.Discounted.delta_star_optimal
-- status  : Proved
-- author  : @naimengye
-- created : 2026-11-25T18:32:11.109493+00:00
-- url     : https://prove2.me/theorems/3b918da7-4020-560e-a72b-d69fe4bd9b71
-- title:
--   Section 3 remark — the base-stock sequence $\{\delta[y_n^*]\}$ is an optimal $n$-period policy with cost $v_n$
-- statement:
--   Throughout, $b>0$ is the production capacity, $c\ge 0$ the unit order cost, $0<\alpha<1$ the discount factor, $G$ the one-period expected cost of the post-order inventory level, and the demands $D_0, D_1, \dots$ are i.i.d. copies of a nonnegative demand $D$ with a density. The standing assumptions are Assumptions 1–3 of the paper: $G(y)\to\infty$ and $cy+G(y)\to\infty$ as $|y|\to\infty$; $G$ is $C^1$, nonnegative and convex; $G(y)=O(|y|^p)$ for a positive integer $p$; and $D$ has finite moments of all orders up to $p$.
--
--   Fix $n\ge 1$ and let $\bar\delta^*$ be the policy sequence that uses $\delta[y_{n-t}^*]$ in period $t$ (when $n-t$ periods remain), $t=0,\dots,n-1$. Then $\bar\delta^*$ is a policy sequence, and for every initial inventory $x$:
--
--   1. its expected discounted cost over the periods $t=0,\dots,n-1$ equals $v_n(x)$:
--   $$\mathbb E\Big[\sum_{t=0}^{n-1}\alpha^t\big(c(y_t-x_t)+G(y_t)\big)\Big] = v_n(x);$$
--   2. no policy sequence $\bar\delta$ has a smaller expected discounted cost over the periods $t=0,\dots,n-1$ from $x$.
--
--   So the sequence of one-period policies $\{\delta[y_n^*]\}$ specifies an optimal $n$-period policy, and $v_n(x)$, defined by the functional equations, is the minimal expected $n$-period discounted cost. The proof of Theorem 4(a) uses exactly this, comparing $v_n$ with the cost of an arbitrary stationary base-stock policy.
--
--   **Formalization Note** In periods $t\ge n$ the sequence uses $\delta[y_0^*]$, an arbitrary base-stock level; these periods do not enter the $n$-period cost.
--
--   Differences from the source:
--   - reading: δ̄* = {δ[y_n*]} 'specifies an optimal n-period policy for all n ≥ 1'; v_n is 'the minimal expected discounted cost with n periods remaining' → the policy using δ[y_{n−t}*] in period t is a policy sequence, its expected cost over periods 0..n−1 equals v_n(x), and it is at most the n-period cost of every policy sequence; reason: the sequence is indexed by periods remaining; the n-period cost sums periods 0..n−1, which is the paper's EB_{n−1} (its proof of Theorem 4(a) writes EB_n for the same quantity)
--   - encoding: v_n defined as the minimal n-period cost, satisfying the functional equations → v_n defined by the functional equations; its identity with the minimal n-period cost is part of this statement; reason: a definition by recursion has no junk values; the optimality meaning becomes a checkable claim
-- source:
--   Federgruen & Zipkin (1986), An Inventory Model with Limited Production Capacity and Uncertain Demands II. The Discounted-Cost Criterion, Math. Oper. Res. 11(2) 208-215, doi:10.1287/moor.11.2.208 (published version), p. 211 (PDF p. 4), unnumbered remark after the proof of Theorem 2

import Mathlib
import Definitions.hex_a8.hex_2a.Def_CapacitatedInventory_Discounted_FiniteHorizon

open MeasureTheory
open scoped ENNReal

namespace CapacitatedInventory.Discounted

/-- **Section 3, remark after Theorem 2** (Federgruen–Zipkin 1986, p. 211). The sequence of
base-stock policies `δ̄* = {δ[y_n*]}` specifies an optimal `n`-period policy for every `n ≥ 1`:
the policy sequence that uses `δ[y_{n-t}*]` in period `t` (with `n - t` periods remaining) is a
policy sequence, its expected discounted cost over periods `0, …, n-1` from `x` equals `v_n(x)`,
and no policy sequence has a smaller expected `n`-period discounted cost from `x`. -/
theorem delta_star_optimal (M : Data) (hM : M.Standing) (b : ℝ) (hb : 0 < b) :
    ∀ n : ℕ, 1 ≤ n →
      IsPolicySeq b (fun t => baseStock b (yStar M b (n - t))) ∧
      ∀ x : ℝ,
        nPeriodCost M (fun t => baseStock b (yStar M b (n - t))) n x =
          ENNReal.ofReal (value M b n x) ∧
        ∀ π : ℕ → ℝ → ℝ, IsPolicySeq b π →
          nPeriodCost M (fun t => baseStock b (yStar M b (n - t))) n x ≤ nPeriodCost M π n x := by sorry

end CapacitatedInventory.Discounted
