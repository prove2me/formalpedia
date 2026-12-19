-- Prove2me | Theorems.hex_36.hex_fb.Thm_CarbonPricingTraffic_section_7_multi_pollutant_trial_and_error_separate_steps_budget_schedule
-- name    : CarbonPricingTraffic.section_7_multi_pollutant_trial_and_error_separate_steps_budget_schedule
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T11:21:04.367661+00:00
-- url     : https://prove2.me/theorems/36fb49c0-cdd8-5184-a4a8-a626b60d0882
-- title:
--   Trial-and-error pricing against a phased-in cap B_k → B (summable deviations) converges to a market equilibrium for B
-- statement:
--   **Trial-and-error pricing against a time-varying cap $B_k$ that converges summably to $B$ reaches a market equilibrium for the limit cap $B$.**
--
--   Let $\tau$ be continuous and $\mu$-strongly monotone on the set $F$ of feasible flows ($\mu>0$). There are pollutants $j\in J$ with constant per-unit emission factors $g_j\in\mathbb R^P$ and total emissions $G_j(z)=\sum_pg_{j,p}z_p$. For every price vector $l\ge0$ fix an equilibrium $x(l)\in\mathrm{WE}(\tau+\sum_jl_jg_j)$.
--
--   The regulator phases in the cap: in period $k$ it enforces the budget vector $B_k\in\mathbb R^J$, and these budgets approach a limit budget $B$ summably in the weighted norm,
--   $$\sum_{k\ge0}\Big(\sum_jw_j\,(B_{k,j}-B_j)^2\Big)^{1/2}<\infty,\qquad w_j>0 .$$
--   From any $\lambda_0\ge0$ it runs trial-and-error pricing with pollutant-specific steps $\alpha w_j$ against the current budget,
--   $$\lambda_{k+1,j}=\max\big(0,\ \lambda_{k,j}+\alpha w_j\,(G_j(x(\lambda_k))-B_{k,j})\big),\qquad\alpha\sum_jw_j\|g_j\|^2<2\mu .$$
--   Assume the limit budget $B$ is feasible. Then there is a market equilibrium $(\bar\lambda,\bar x)$ for $B$: $\bar\lambda\ge0$, $\bar x\in\mathrm{WE}(\tau+\sum_j\bar\lambda_jg_j)$, $G_j(\bar x)\le B_j$ for all $j$, and $\bar\lambda_j(G_j(\bar x)-B_j)=0$. Moreover:
--
--   1. the prices converge, $\lambda_k\to\bar\lambda$, and the flows converge, $\sum_p(x(\lambda_k)_p-\bar x_p)^2\to0$;
--   2. the emissions converge, $G_j(x(\lambda_k))\to G_j(\bar x)$, and $G_j(x(\lambda_k))\to B_j$ whenever $\bar\lambda_j>0$;
--   3. for every $\varepsilon>0$, eventually $G_j(x(\lambda_k))\le B_j+\varepsilon$ for all $j$.
--
--   This models a cap that is tightened in stages, for example a declining annual budget that settles at a long-run target. The pricing rule does not need to know the target in advance; it only reacts to the current budget, and convergence holds as long as the schedule settles quickly enough for the deviations to be summable.
--
--   **Formalization Note** Equilibria are taken in the sense of the shared model definition `Inst.WE` with constant emission rates `Inst.constExt g`; feasibility of the limit budget is `Inst.Respects`.
-- source:
--   Griesbach, Harks, Klimm, Markl, Warode, Carbon Pricing in Traffic Networks, arXiv:2508.09280v2, https://arxiv.org/abs/2508.09280, Section 7 (Conclusion), p. 40 (robust pricing rules; dynamic settings as next steps; several pollutants); Definition 2.2, p. 9 (feasible budgets); Section 5.3, pp. 33-34 (market equilibria of emission-credit markets)

import Mathlib
import Definitions.hex_0e.hex_42.Def_CarbonPricingTraffic_Model

namespace CarbonPricingTraffic

/-- If the cap B_k varies over time with Σ_k ‖B_k − B‖_w < ∞, multi-pollutant trial-and-error pricing with steps α w_j against the current cap converges to a market equilibrium for the limit cap B (feasible); prices, flows and emissions converge and the limit cap is eventually met up to any ε. -/
theorem section_7_multi_pollutant_trial_and_error_separate_steps_budget_schedule (N : Inst) {J : Type} [Fintype J] [DecidableEq J]
    (τ : N.Flow → N.Flow) (hτ : ContinuousOn τ N.feasible) (μ : ℝ) (hμ : 0 < μ)
    (hsm : ∀ x ∈ N.feasible, ∀ y ∈ N.feasible,
      μ * ∑ ip, (x ip - y ip) ^ 2 ≤ ∑ ip, (τ x ip - τ y ip) * (x ip - y ip))
    (g : J → N.Path → ℝ) (B : J → ℝ) (w : J → ℝ) (hw : ∀ j, 0 < w j)
    (hfeas : ∃ y ∈ N.feasible, N.Respects (Inst.constExt g) B y)
    (α : ℝ) (hα : 0 < α) (hαC : α * ∑ j, w j * ∑ ip, g j ip ^ 2 < 2 * μ)
    (xs : (J → ℝ) → N.Flow) (hxs : ∀ l : J → ℝ, (∀ j, 0 ≤ l j) → xs l ∈ N.WE τ (Inst.constExt g) l)
    (Bs : ℕ → J → ℝ) (hBs : Summable fun k => Real.sqrt (∑ j, w j * (Bs k j - B j) ^ 2))
    (lam : ℕ → J → ℝ) (h0 : ∀ j, 0 ≤ lam 0 j)
    (hstep : ∀ k j, lam (k + 1) j =
      max 0 (lam k j + α * w j * (Inst.totalExt (Inst.constExt g) j (xs (lam k)) - Bs k j))) :
    ∃ lb : J → ℝ, ∃ xb : N.Flow, (∀ j, 0 ≤ lb j) ∧ xb ∈ N.WE τ (Inst.constExt g) lb ∧
      N.Respects (Inst.constExt g) B xb ∧
      (∀ j, lb j * (Inst.totalExt (Inst.constExt g) j xb - B j) = 0) ∧
      Filter.Tendsto lam Filter.atTop (nhds lb) ∧
      Filter.Tendsto (fun k => ∑ ip, (xs (lam k) ip - xb ip) ^ 2) Filter.atTop (nhds 0) ∧
      (∀ j, Filter.Tendsto (fun k => Inst.totalExt (Inst.constExt g) j (xs (lam k)))
        Filter.atTop (nhds (Inst.totalExt (Inst.constExt g) j xb))) ∧
      (∀ j, 0 < lb j → Filter.Tendsto (fun k => Inst.totalExt (Inst.constExt g) j (xs (lam k)))
        Filter.atTop (nhds (B j))) ∧
      ∀ ε : ℝ, 0 < ε → ∀ᶠ k in Filter.atTop, ∀ j,
        Inst.totalExt (Inst.constExt g) j (xs (lam k)) ≤ B j + ε := by sorry

end CarbonPricingTraffic
