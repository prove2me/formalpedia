-- Prove2me | Theorems.hex_0f.hex_97.Thm_CarbonPricingTraffic_section_4_3_multi_pollutant_not_upward_closed
-- name    : CarbonPricingTraffic.section_4_3_multi_pollutant_not_upward_closed
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T21:01:12.814388+00:00
-- url     : https://prove2.me/theorems/0f978f56-76bc-5134-90c0-63e7ba22b3dd
-- title:
--   Several pollutants: the implementing price set need not be upward closed
-- statement:
--   For a single pollutant, raising the carbon price never increases emissions, so the prices that implement a budget form an up-ray $[\underline\lambda, \infty)$. This example shows that the analogous statement fails with several pollutants: raising the price of one pollutant can push traffic onto a route that emits another and break that pollutant's budget.
--
--   Consider one commodity with demand $1$ and two parallel paths with travel times
--   $$
--   \tau_0(x) = x_0, \qquad \tau_1(x) = x_1 .
--   $$
--   Path $j \in \{0,1\}$ emits only pollutant $j$, at rate $1$. Under a price vector $\lambda = (\lambda_0, \lambda_1)$ the path costs are $c^\lambda_0(x) = x_0 + \lambda_0$ and $c^\lambda_1(x) = x_1 + \lambda_1$, and the emissions are $G_0(x) = x_0$ and $G_1(x) = x_1$. Take the budget $B = (1/2, 1)$, and let $S$ be the set of price vectors $\lambda \ge 0$ that strictly implement $B$, meaning every Wardrop equilibrium of $c^\lambda$ respects $B$ (Definition 2.2.4). Then:
--
--   1. The travel times are strictly monotone: $\langle\tau(x)-\tau(y), x-y\rangle > 0$ for distinct flows $x, y$.
--   2. The implementing set is the cone
--   $$
--   S = \{\lambda \in \mathbb{R}^2_{\ge 0} : \lambda_1 \le \lambda_0\}.
--   $$
--   3. $(0,0) \in S$ but $(0,1) \notin S$. Raising only the price of pollutant $1$ moves traffic onto path $0$ and violates the budget of pollutant $0$.
--
--   In the source, the monotonicity results of Section 4.3 (Lemma 4.1) concern a single pollutant. This example shows that their order-theoretic consequence, that every price above an implementing price also implements the budget, does not extend coordinatewise to several pollutants. A regulator adjusting one pollutant's price must re-check the budgets of all the others.
-- source:
--   Griesbach, Harks, Klimm, Markl, Warode, Carbon Pricing in Traffic Networks, arXiv:2508.09280v2, https://arxiv.org/abs/2508.09280: "Pricing multiple pollutants" (Section 1, p. 4); Definition 2.2.4 (p. 9); Section 4.3 and Lemma 4.1 (p. 25, single-pollutant monotonicity). Example: the coordinatewise analogue fails for two pollutants.

import Mathlib
import Definitions.hex_0e.hex_42.Def_CarbonPricingTraffic_Model

namespace CarbonPricingTraffic

/-- **Several pollutants: raising one price can break another budget, so the implementing price
set is not upward closed** (Griesbach, Harks, Klimm, Markl and Warode, Carbon Pricing in Traffic
Networks, arXiv:2508.09280v2: pricing multiple pollutants, Section 1, p. 4; strict implementability,
Definition 2.2.4, p. 9; monotonicity in the price, Section 4.3 and Lemma 4.1, p. 25, which for one
pollutant makes the implementing prices an up-ray). Take one commodity with demand `1` and two paths
with travel times `τ_p(x) = x_p`. Path `j` emits only pollutant `j`, at rate `1`. The budget is
`B = (1/2, 1)`. Then:
1. `τ` is strictly monotone.
2. The set `S` of price vectors `λ ≥ 0` for which every Wardrop equilibrium respects `B` is exactly
   `{λ ≥ 0 : λ₁ ≤ λ₀}`.
3. `0 ∈ S`, but `(0, 1) ∉ S`, although `(0, 1) ≥ 0` componentwise. -/
theorem section_4_3_multi_pollutant_not_upward_closed :
    let N : Inst := { I := Unit, P := fun _ => Fin 2, d := fun _ => 1, d_pos := fun _ => one_pos }
    let τ : N.Flow → N.Flow := fun x ip => x ip
    let g0 : Fin 2 → N.Path → ℝ := fun j ip => if ip.2 = j then 1 else 0
    let B : Fin 2 → ℝ := fun j => if j = 0 then 1 / 2 else 1
    let S : Set (Fin 2 → ℝ) := {l | (∀ j, 0 ≤ l j) ∧
      ∀ x ∈ N.WE τ (Inst.constExt g0) l, N.Respects (Inst.constExt g0) B x}
    (∀ x ∈ N.feasible, ∀ y ∈ N.feasible, x ≠ y →
      0 < ∑ ip, (τ x ip - τ y ip) * (x ip - y ip)) ∧
    S = {l | (∀ j, 0 ≤ l j) ∧ l 1 ≤ l 0} ∧
    (0 : Fin 2 → ℝ) ∈ S ∧ (fun j => if j = 0 then 0 else 1) ∉ S := by sorry

end CarbonPricingTraffic
