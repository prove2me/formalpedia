-- Prove2me | Theorems.hex_05.hex_ab.Thm_CarbonPricingTraffic_section_7_price_corridor_trial_and_error_convergence
-- name    : CarbonPricingTraffic.section_7_price_corridor_trial_and_error_convergence
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T00:53:50.184512+00:00
-- url     : https://prove2.me/theorems/05abfb35-66c8-50bf-9f37-0a767edffb82
-- title:
--   Trial-and-error pricing in a price corridor converges to a corridor equilibrium
-- statement:
--   This result shows that a regulator who runs decentralized trial-and-error pricing of several pollutants inside a price corridor (a price floor and a price ceiling, as in ETS-II style price-stability mechanisms) always ends up at a corridor equilibrium, whatever the budgets.
--
--   Let $\tau$ be continuous and $\mu$-strongly monotone on the set of feasible flows ($\mu>0$). There are pollutants $j\in J$ with constant per-unit emission factors $g_j\in\mathbb R^P$, total emissions $G_j(z)=\sum_pg_{j,p}z_p$, and budgets $B_j\in\mathbb R$. For each pollutant there is a price corridor $0\le\ell_j\le h_j$. For every price vector $l\ge0$ fix an equilibrium $x(l)\in\mathrm{WE}(\tau+\sum_jl_jg_j)$.
--
--   From any $\lambda_0\ge0$, the regulator updates
--   $$\lambda_{k+1,j}=\min\Big(h_j,\ \max\big(\ell_j,\ \lambda_{k,j}+\alpha\,(G_j(x(\lambda_k))-B_j)\big)\Big),\qquad \alpha\sum_j\|g_j\|^2<2\mu .$$
--   Then there are prices $\bar\lambda$ with $\ell_j\le\bar\lambda_j\le h_j$ and a flow $\bar x\in\mathrm{WE}(\tau+\sum_j\bar\lambda_jg_j)$ such that:
--
--   1. if $\bar\lambda_j>\ell_j$, then $G_j(\bar x)\ge B_j$;
--   2. if $\bar\lambda_j<h_j$, then $G_j(\bar x)\le B_j$;
--   3. $\lambda_k\to\bar\lambda$;
--   4. $\|x(\lambda_k)-\bar x\|^2\to0$.
--
--   So $(\bar\lambda,\bar x)$ is a corridor equilibrium: the budget binds whenever the price lies strictly inside its corridor, may be undershot only at the floor, and may be exceeded only at the ceiling.
-- source:
--   Griesbach, Harks, Klimm, Markl, Warode, Carbon Pricing in Traffic Networks, arXiv:2508.09280v2, https://arxiv.org/abs/2508.09280, Section 7 (Conclusion), p. 40 (several pollutants; robust pricing rules); Section 1, p. 3 (ETS-II for road transport); Section 5.3, pp. 33-34 (market equilibria of emission-credit markets)

import Mathlib
import Definitions.hex_0e.hex_42.Def_CarbonPricingTraffic_Model

namespace CarbonPricingTraffic

/-- **Trial-and-error pricing in a price corridor converges to a corridor equilibrium**
(Griesbach, Harks, Klimm, Markl and Warode, Carbon Pricing in Traffic Networks, arXiv:2508.09280v2,
Section 7, p. 40: several pollutants and robust pricing rules; Section 1, p. 3, emissions trading for
road transport (ETS-II); Section 5.3, pp. 33–34, market equilibria of credit markets). Let `τ` be
continuous and `μ`-strongly monotone on the feasible set, `g_j` constant emission factors of `J`
pollutants with budgets `B_j`, `0 ≤ lo_j ≤ hi_j` price corridors, and `xs l ∈ WE(τ + Σ_j l_j g_j)` for
`l ≥ 0`. From any `λ_0 ≥ 0`, update `λ_{k+1,j} = min(hi_j, max(lo_j, λ_{k,j} + α (G_j(x(λ_k)) − B_j)))`
with `α Σ_j ‖g_j‖² < 2μ`. Then `λ_k` converges to a corridor equilibrium price vector `λ̄`
(`lo ≤ λ̄ ≤ hi`, with an equilibrium flow `x̄ ∈ WE(λ̄)` such that `G_j(x̄) ≥ B_j` when `λ̄_j > lo_j`
and `G_j(x̄) ≤ B_j` when `λ̄_j < hi_j`), and `‖x(λ_k) − x̄‖² → 0`. No feasibility assumption on the
budgets is needed. -/
theorem section_7_price_corridor_trial_and_error_convergence (N : Inst) {J : Type} [Fintype J] [DecidableEq J]
    (τ : N.Flow → N.Flow) (hτ : ContinuousOn τ N.feasible) (μ : ℝ) (hμ : 0 < μ)
    (hsm : ∀ x ∈ N.feasible, ∀ y ∈ N.feasible,
      μ * ∑ ip, (x ip - y ip) ^ 2 ≤ ∑ ip, (τ x ip - τ y ip) * (x ip - y ip))
    (g : J → N.Path → ℝ) (B : J → ℝ) (lo hi : J → ℝ) (hlo : ∀ j, 0 ≤ lo j)
    (hlohi : ∀ j, lo j ≤ hi j)
    (α : ℝ) (hα : 0 < α) (hαC : α * ∑ j, ∑ ip, g j ip ^ 2 < 2 * μ)
    (xs : (J → ℝ) → N.Flow) (hxs : ∀ l : J → ℝ, (∀ j, 0 ≤ l j) → xs l ∈ N.WE τ (Inst.constExt g) l)
    (lam : ℕ → J → ℝ) (h0 : ∀ j, 0 ≤ lam 0 j)
    (hstep : ∀ k j, lam (k + 1) j =
      min (hi j) (max (lo j) (lam k j + α * (Inst.totalExt (Inst.constExt g) j (xs (lam k)) - B j)))) :
    ∃ lb : J → ℝ, ∃ xb : N.Flow, (∀ j, lo j ≤ lb j ∧ lb j ≤ hi j) ∧
      xb ∈ N.WE τ (Inst.constExt g) lb ∧
      (∀ j, lo j < lb j → B j ≤ Inst.totalExt (Inst.constExt g) j xb) ∧
      (∀ j, lb j < hi j → Inst.totalExt (Inst.constExt g) j xb ≤ B j) ∧
      Filter.Tendsto lam Filter.atTop (nhds lb) ∧
      Filter.Tendsto (fun k => ∑ ip, (xs (lam k) ip - xb ip) ^ 2) Filter.atTop (nhds 0) := by sorry

end CarbonPricingTraffic
