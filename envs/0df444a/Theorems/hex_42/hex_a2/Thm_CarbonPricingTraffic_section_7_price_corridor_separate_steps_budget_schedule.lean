-- Prove2me | Theorems.hex_42.hex_a2.Thm_CarbonPricingTraffic_section_7_price_corridor_separate_steps_budget_schedule
-- name    : CarbonPricingTraffic.section_7_price_corridor_separate_steps_budget_schedule
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T11:21:19.951758+00:00
-- url     : https://prove2.me/theorems/42a2f45c-f9b7-5da4-9b54-5d5c8b0fb6c3
-- title:
--   Corridor pricing against a phased-in cap B_k → B (summable deviations) converges to a corridor equilibrium for B
-- statement:
--   **Corridor trial-and-error pricing against a time-varying cap $B_k$ that converges summably to $B$ reaches a corridor equilibrium for the limit cap $B$.**
--
--   Let $\tau$ be continuous and $\mu$-strongly monotone on the set of feasible flows ($\mu>0$). There are pollutants $j\in J$ with constant per-unit emission factors $g_j\in\mathbb R^P$, total emissions $G_j(z)=\sum_pg_{j,p}z_p$, and price corridors $0\le\ell_j\le h_j$. For every price vector $l\ge0$ fix an equilibrium $x(l)\in\mathrm{WE}(\tau+\sum_jl_jg_j)$.
--
--   The regulator phases in the cap: in period $k$ it enforces the budget vector $B_k\in\mathbb R^J$, and these budgets approach a limit budget $B$ summably in the weighted norm,
--   $$\sum_{k\ge0}\Big(\sum_jw_j\,(B_{k,j}-B_j)^2\Big)^{1/2}<\infty,\qquad w_j>0 .$$
--   From any $\lambda_0\ge0$ it runs corridor pricing with pollutant-specific steps $\alpha w_j$ against the current budget,
--   $$\lambda_{k+1,j}=\min\Big(h_j,\ \max\big(\ell_j,\ \lambda_{k,j}+\alpha w_j\,(G_j(x(\lambda_k))-B_{k,j})\big)\Big),\qquad\alpha\sum_jw_j\|g_j\|^2<2\mu .$$
--   Then there is a corridor equilibrium $(\bar\lambda,\bar x)$ for $B$: $\ell\le\bar\lambda\le h$, $\bar x\in\mathrm{WE}(\tau+\sum_j\bar\lambda_jg_j)$, $G_j(\bar x)\ge B_j$ whenever $\bar\lambda_j>\ell_j$, and $G_j(\bar x)\le B_j$ whenever $\bar\lambda_j<h_j$. Moreover:
--
--   1. the prices converge, $\lambda_k\to\bar\lambda$, and the flows converge, $\sum_p(x(\lambda_k)_p-\bar x_p)^2\to0$;
--   2. the emissions converge, $G_j(x(\lambda_k))\to G_j(\bar x)$;
--   3. if $\bar\lambda_j<h_j$, then for every $\varepsilon>0$, eventually $G_j(x(\lambda_k))\le B_j+\varepsilon$;
--   4. if $\bar\lambda_j>\ell_j$, then for every $\varepsilon>0$, eventually $G_j(x(\lambda_k))\ge B_j-\varepsilon$.
--
--   This models a cap that is tightened in stages under a price corridor, as in the ETS-II design with a price ceiling. The rule only reacts to the current budget, and no feasibility assumption on the limit budget is needed.
--
--   **Formalization Note** Equilibria are taken in the sense of the shared model definition `Inst.WE` with constant emission rates `Inst.constExt g`.
-- source:
--   Griesbach, Harks, Klimm, Markl, Warode, Carbon Pricing in Traffic Networks, arXiv:2508.09280v2, https://arxiv.org/abs/2508.09280, Section 7 (Conclusion), p. 40 (robust pricing rules; dynamic settings as next steps; several pollutants); Section 1, p. 3 (ETS-II for road transport; price corridors); Section 5.3, pp. 33-34 (market equilibria of emission-credit markets)

import Mathlib
import Definitions.hex_0e.hex_42.Def_CarbonPricingTraffic_Model

namespace CarbonPricingTraffic

/-- If the cap B_k varies over time with Σ_k ‖B_k − B‖_w < ∞, corridor trial-and-error pricing with steps α w_j against the current cap converges to a corridor equilibrium for the limit cap B; prices, flows and emissions converge. -/
theorem section_7_price_corridor_separate_steps_budget_schedule (N : Inst) {J : Type} [Fintype J] [DecidableEq J]
    (τ : N.Flow → N.Flow) (hτ : ContinuousOn τ N.feasible) (μ : ℝ) (hμ : 0 < μ)
    (hsm : ∀ x ∈ N.feasible, ∀ y ∈ N.feasible,
      μ * ∑ ip, (x ip - y ip) ^ 2 ≤ ∑ ip, (τ x ip - τ y ip) * (x ip - y ip))
    (g : J → N.Path → ℝ) (B : J → ℝ) (lo hi : J → ℝ) (hlo : ∀ j, 0 ≤ lo j)
    (hlohi : ∀ j, lo j ≤ hi j) (w : J → ℝ) (hw : ∀ j, 0 < w j)
    (α : ℝ) (hα : 0 < α) (hαC : α * ∑ j, w j * ∑ ip, g j ip ^ 2 < 2 * μ)
    (xs : (J → ℝ) → N.Flow) (hxs : ∀ l : J → ℝ, (∀ j, 0 ≤ l j) → xs l ∈ N.WE τ (Inst.constExt g) l)
    (Bs : ℕ → J → ℝ) (hBs : Summable fun k => Real.sqrt (∑ j, w j * (Bs k j - B j) ^ 2))
    (lam : ℕ → J → ℝ) (h0 : ∀ j, 0 ≤ lam 0 j)
    (hstep : ∀ k j, lam (k + 1) j = min (hi j) (max (lo j)
      (lam k j + α * w j * (Inst.totalExt (Inst.constExt g) j (xs (lam k)) - Bs k j)))) :
    ∃ lb : J → ℝ, ∃ xb : N.Flow, (∀ j, lo j ≤ lb j ∧ lb j ≤ hi j) ∧
      xb ∈ N.WE τ (Inst.constExt g) lb ∧
      (∀ j, lo j < lb j → B j ≤ Inst.totalExt (Inst.constExt g) j xb) ∧
      (∀ j, lb j < hi j → Inst.totalExt (Inst.constExt g) j xb ≤ B j) ∧
      Filter.Tendsto lam Filter.atTop (nhds lb) ∧
      Filter.Tendsto (fun k => ∑ ip, (xs (lam k) ip - xb ip) ^ 2) Filter.atTop (nhds 0) ∧
      (∀ j, Filter.Tendsto (fun k => Inst.totalExt (Inst.constExt g) j (xs (lam k)))
        Filter.atTop (nhds (Inst.totalExt (Inst.constExt g) j xb))) ∧
      (∀ j, lb j < hi j → ∀ ε : ℝ, 0 < ε → ∀ᶠ k in Filter.atTop,
        Inst.totalExt (Inst.constExt g) j (xs (lam k)) ≤ B j + ε) ∧
      (∀ j, lo j < lb j → ∀ ε : ℝ, 0 < ε → ∀ᶠ k in Filter.atTop,
        B j - ε ≤ Inst.totalExt (Inst.constExt g) j (xs (lam k))) := by sorry

end CarbonPricingTraffic
