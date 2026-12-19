-- Prove2me | Theorems.hex_02.hex_b4.Thm_CarbonPricingTraffic_section_7_multi_pollutant_trial_and_error_compliance
-- name    : CarbonPricingTraffic.section_7_multi_pollutant_trial_and_error_compliance
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T23:52:40.468321+00:00
-- url     : https://prove2.me/theorems/02b4aa1d-5d37-5798-830b-1cf8bfb74922
-- title:
--   Trial-and-error credit prices achieve asymptotic budget compliance
-- statement:
--   This result shows that decentralized trial-and-error credit pricing meets any feasible multi-pollutant budget asymptotically, with no assumption beyond continuity and strong monotonicity of the travel times.
--
--   Let $\tau$ be continuous and $\mu$-strongly monotone on the set $F$ of feasible flows ($\mu>0$). For each pollutant $j\in J$ let $g_j\in\mathbb R^P$ be constant emission factors with total emissions $G_j(x)=\sum_pg_{j,p}x_p$, and let $B\in\mathbb R^J$ be a budget vector that some feasible flow respects (a feasible budget in the sense of Definition 2.2). For every price vector $l\ge0$ fix an equilibrium $x(l)\in\mathrm{WE}(\tau+\sum_jl_jg_j)$. Starting from any $\lambda_0\ge0$, update each price by its own excess emissions,
--   $$\lambda_{k+1,j}=\max\Big(0,\ \lambda_{k,j}+\alpha\big(G_j(x(\lambda_k))-B_j\big)\Big),\qquad\alpha\sum_j\|g_j\|^2<2\mu.$$
--   Then there is a feasible flow $x^*$ respecting $B$ such that:
--
--   1. the realized flows converge to it: $\|x(\lambda_k)-x^*\|^2\to0$;
--   2. emissions converge: $G_j(x(\lambda_k))\to G_j(x^*)\le B_j$ for every pollutant $j$;
--   3. compliance holds asymptotically: for every $\varepsilon>0$, from some round on $G_j(x(\lambda_k))\le B_j+\varepsilon$ for all $j$ simultaneously.
--
--   The flow $x^*$ is the flow of a market equilibrium of the credit schemes, which exists for every feasible budget vector.
-- source:
--   Griesbach, Harks, Klimm, Markl, Warode, Carbon Pricing in Traffic Networks, arXiv:2508.09280v2, https://arxiv.org/abs/2508.09280, Definition 2.2, p. 9; Section 5.3, pp. 33-34 (market equilibria of tradable credit schemes); Section 7 (Conclusion), p. 40 (robust pricing rules)

import Mathlib
import Definitions.hex_0e.hex_42.Def_CarbonPricingTraffic_Model

namespace CarbonPricingTraffic

/-- **Trial-and-error credit prices achieve asymptotic compliance for every feasible budget
vector** (Griesbach, Harks, Klimm, Markl and Warode, Carbon Pricing in Traffic Networks,
arXiv:2508.09280v2, Definition 2.2, p. 9, feasible budgets; Section 5.3, pp. 33–34, market
equilibria of tradable credit schemes; Section 7, p. 40, robust pricing rules). Let `τ` be continuous
and `μ`-strongly monotone on the feasible set (`μ > 0`), `g_j` constant factors of pollutants
`j ∈ J`, `B` a budget vector respected by some feasible flow, and `xs l ∈ WE(τ + ∑_j l_j g_j)` for
`l ≥ 0`. Run the per-pollutant trial-and-error update
`λ_{k+1,j} = max(0, λ_{k,j} + α (G_j(x(λ_k)) − B_j))` from any `λ₀ ≥ 0`, with
`α ∑_j ‖g_j‖² < 2μ`. Then there is a feasible flow `x*` respecting `B` such that
1. `‖x(λ_k) − x*‖² → 0`;
2. `G_j(x(λ_k)) → G_j(x*)` for every pollutant `j`;
3. for every `ε > 0`, eventually `G_j(x(λ_k)) ≤ B_j + ε` for all `j`. -/
theorem section_7_multi_pollutant_trial_and_error_compliance (N : Inst) {J : Type} [Fintype J] [DecidableEq J]
    (τ : N.Flow → N.Flow) (hτ : ContinuousOn τ N.feasible) (μ : ℝ) (hμ : 0 < μ)
    (hsm : ∀ x ∈ N.feasible, ∀ y ∈ N.feasible,
      μ * ∑ ip, (x ip - y ip) ^ 2 ≤ ∑ ip, (τ x ip - τ y ip) * (x ip - y ip))
    (g : J → N.Path → ℝ) (B : J → ℝ)
    (hfeas : ∃ y ∈ N.feasible, N.Respects (Inst.constExt g) B y)
    (α : ℝ) (hα : 0 < α) (hαC : α * ∑ j, ∑ ip, g j ip ^ 2 < 2 * μ)
    (xs : (J → ℝ) → N.Flow) (hxs : ∀ l : J → ℝ, (∀ j, 0 ≤ l j) → xs l ∈ N.WE τ (Inst.constExt g) l)
    (lam : ℕ → J → ℝ) (h0 : ∀ j, 0 ≤ lam 0 j)
    (hstep : ∀ k j, lam (k + 1) j =
      max 0 (lam k j + α * (Inst.totalExt (Inst.constExt g) j (xs (lam k)) - B j))) :
    ∃ xstar ∈ N.feasible, N.Respects (Inst.constExt g) B xstar ∧
      Filter.Tendsto (fun k => ∑ ip, (xs (lam k) ip - xstar ip) ^ 2) Filter.atTop (nhds 0) ∧
      (∀ j, Filter.Tendsto (fun k => Inst.totalExt (Inst.constExt g) j (xs (lam k)))
        Filter.atTop (nhds (Inst.totalExt (Inst.constExt g) j xstar))) ∧
      ∀ ε : ℝ, 0 < ε → ∀ᶠ k in Filter.atTop, ∀ j,
        Inst.totalExt (Inst.constExt g) j (xs (lam k)) ≤ B j + ε := by sorry

end CarbonPricingTraffic
