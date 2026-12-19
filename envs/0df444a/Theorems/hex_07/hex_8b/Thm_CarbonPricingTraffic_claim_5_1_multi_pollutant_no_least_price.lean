-- Prove2me | Theorems.hex_07.hex_8b.Thm_CarbonPricingTraffic_claim_5_1_multi_pollutant_no_least_price
-- name    : CarbonPricingTraffic.claim_5_1_multi_pollutant_no_least_price
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T20:54:48.130113+00:00
-- url     : https://prove2.me/theorems/078b4b5c-6e77-59d5-ba15-2fad2177a9f7
-- title:
--   Several pollutants: no componentwise least implementing price vector
-- statement:
--   This example shows that with several pollutants the set of implementing price vectors may have no smallest element, so "the minimal price" of the single-pollutant theory has no direct analogue.
--
--   Consider one commodity with demand $1$ and two parallel paths with travel times
--   $$
--   \tau_0(x) = x_0, \qquad \tau_1(x) = x_1 .
--   $$
--   Path $0$ is clean, and path $1$ emits each of the two pollutants $j \in \{0, 1\}$ at rate $1$. Under a price vector $\lambda = (\lambda_0, \lambda_1)$ the path costs are
--   $$
--   c^\lambda_0(x) = x_0, \qquad c^\lambda_1(x) = x_1 + \lambda_0 + \lambda_1 ,
--   $$
--   and both total emissions equal $G_0(x) = G_1(x) = x_1$. Take the budget $B = (0, 0)$, and let $S$ be the set of price vectors $\lambda \ge 0$ that strictly implement $B$, meaning every Wardrop equilibrium of $c^\lambda$ respects $B$ (Definition 2.2.4). Then:
--
--   1. The travel times are strictly monotone: $\langle \tau(x) - \tau(y), x - y\rangle > 0$ for distinct flows $x, y$.
--   2. The implementing set is
--   $$
--   S = \{\lambda \in \mathbb{R}^2_{\ge 0} : \lambda_0 + \lambda_1 \ge 1\}.
--   $$
--   3. Both $(1, 0)$ and $(0, 1)$ belong to $S$. Hence no $\lambda \in S$ satisfies $\lambda \le \lambda'$ componentwise for every $\lambda' \in S$.
--   4. For every weight vector $w$ with $w_0, w_1 > 0$ and every $\lambda \in S$,
--   $$
--   w_0 \lambda_0 + w_1 \lambda_1 \ge \min(w_0, w_1).
--   $$
--   The bound is attained at $(1,0)$ or $(0,1)$, so which price vector is cheapest depends on the weights.
--
--   For one pollutant, Lemma 5.6 of the source works with the minimal implementing price $\underline\lambda = \min\{\lambda \ge 0 : \exists x \in \mathrm{WE}(\lambda),\ G(x) \le B\}$. With several pollutants that share a route, only an aggregate price acts on travellers, and the implementing region is a half-plane rather than an orthant. A regulator therefore has to choose a weighting of the prices. This complements the existence of a cheapest weighted price vector proved in [claim_5_1_multi_pollutant_minimal_weighted_price](p2m:theorem/138d27bf-ac98-595f-a03c-cba627dea914).
-- source:
--   Griesbach, Harks, Klimm, Markl, Warode, Carbon Pricing in Traffic Networks, arXiv:2508.09280v2, https://arxiv.org/abs/2508.09280: "Pricing multiple pollutants" (Section 1, p. 4); Definition 2.2.4 (strict implementability, p. 9); minimal price of Lemma 5.6 (p. 34). Example showing that the single-pollutant minimal price has no componentwise analogue for several pollutants.

import Mathlib
import Definitions.hex_0e.hex_42.Def_CarbonPricingTraffic_Model

namespace CarbonPricingTraffic

/-- **Several pollutants: no componentwise least implementing price vector** (Griesbach, Harks,
Klimm, Markl and Warode, Carbon Pricing in Traffic Networks, arXiv:2508.09280v2: pricing multiple
pollutants, Section 1, p. 4; strict implementability, Definition 2.2.4, p. 9; the minimal price
`min{λ ∈ ℝ≥0 | ∃ x ∈ WE(λ) : G(x) ≤ B}` of Lemma 5.6, p. 34, which uses one pollutant). Take one
commodity with demand `1` and two paths with travel times `τ_p(x) = x_p`. Path `0` is clean, and
path `1` emits both pollutants at rate `1`. The budget is `B = (0, 0)`. Then:
1. `τ` is strictly monotone.
2. The set `S` of price vectors `λ ≥ 0` for which every Wardrop equilibrium respects `B` is exactly
   `{λ ≥ 0 : λ₀ + λ₁ ≥ 1}`.
3. `(1, 0)` and `(0, 1)` both lie in `S`, so `S` has no componentwise least element.
4. For weights `w > 0`, every `λ ∈ S` has `w₀λ₀ + w₁λ₁ ≥ min(w₀, w₁)`. -/
theorem claim_5_1_multi_pollutant_no_least_price :
    let N : Inst := { I := Unit, P := fun _ => Fin 2, d := fun _ => 1, d_pos := fun _ => one_pos }
    let τ : N.Flow → N.Flow := fun x ip => x ip
    let g0 : Fin 2 → N.Path → ℝ := fun _ ip => if ip.2 = 0 then 0 else 1
    let B : Fin 2 → ℝ := fun _ => 0
    let S : Set (Fin 2 → ℝ) := {l | (∀ j, 0 ≤ l j) ∧
      ∀ x ∈ N.WE τ (Inst.constExt g0) l, N.Respects (Inst.constExt g0) B x}
    (∀ x ∈ N.feasible, ∀ y ∈ N.feasible, x ≠ y →
      0 < ∑ ip, (τ x ip - τ y ip) * (x ip - y ip)) ∧
    S = {l | (∀ j, 0 ≤ l j) ∧ 1 ≤ l 0 + l 1} ∧
    (fun j => if j = 0 then 1 else 0) ∈ S ∧ (fun j => if j = 0 then 0 else 1) ∈ S ∧
    (¬ ∃ l ∈ S, ∀ l' ∈ S, ∀ j, l j ≤ l' j) ∧
    ∀ w : Fin 2 → ℝ, (∀ j, 0 < w j) → ∀ l ∈ S, min (w 0) (w 1) ≤ w 0 * l 0 + w 1 * l 1 := by sorry

end CarbonPricingTraffic
