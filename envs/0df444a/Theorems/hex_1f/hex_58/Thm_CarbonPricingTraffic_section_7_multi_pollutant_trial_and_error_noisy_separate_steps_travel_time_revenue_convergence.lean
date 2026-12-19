-- Prove2me | Theorems.hex_1f.hex_58.Thm_CarbonPricingTraffic_section_7_multi_pollutant_trial_and_error_noisy_separate_steps_travel_time_revenue_convergence
-- name    : CarbonPricingTraffic.section_7_multi_pollutant_trial_and_error_noisy_separate_steps_travel_time_revenue_convergence
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T11:02:44.728729+00:00
-- url     : https://prove2.me/theorems/1f58689f-4ad3-5e3f-99a2-3ff58941c9d4
-- title:
--   Noisy multi-pollutant pricing with pollutant-specific steps: travel times, total travel time and charge revenue converge
-- statement:
--   **Under noisy multi-pollutant trial-and-error pricing with pollutant-specific step sizes, travel times, total travel time and charge revenue converge, and so does the revenue computed from the measurements.**
--
--   Let $\tau$ be continuous and $\mu$-strongly monotone on the set $F$ of feasible flows ($\mu>0$). There are pollutants $j\in J$ with constant per-unit emission factors $g_j\in\mathbb R^P$, total emissions $G_j(z)=\sum_pg_{j,p}z_p$, and budgets $B_j$. Assume some feasible flow respects every budget (a feasible budget in the sense of Definition 2.2). For every price vector $l\ge0$ fix an equilibrium $x(l)\in\mathrm{WE}(\tau+\sum_jl_jg_j)$.
--
--   Fix weights $w_j>0$ and a base step $\alpha>0$. Instead of the true emissions, the regulator observes measurements $o_{k,j}$ and updates each price with its own step $\alpha w_j$, from any $\lambda_0\ge0$:
--   $$\lambda_{k+1,j}=\max\big(0,\ \lambda_{k,j}+\alpha w_j(o_{k,j}-B_j)\big),\qquad\alpha\sum_jw_j\|g_j\|^2<2\mu .$$
--   Assume the weighted measurement errors $\nu_k=\big(\sum_jw_j(o_{k,j}-G_j(x(\lambda_k)))^2\big)^{1/2}$ are summable.
--   Then there is a market equilibrium $(\bar\lambda,\bar x)$, with $\bar\lambda\ge0$, $\bar x\in\mathrm{WE}(\tau+\sum_j\bar\lambda_jg_j)$, $G_j(\bar x)\le B_j$ and $\bar\lambda_j(G_j(\bar x)-B_j)=0$, such that $\lambda_k\to\bar\lambda$ and:
--
--   1. path travel times converge: $\tau_p(x(\lambda_k))\to\tau_p(\bar x)$ for every path $p$;
--   2. total travel time converges:
--   $$\sum_p\tau_p(x(\lambda_k))\,x_p(\lambda_k)\ \longrightarrow\ \sum_p\tau_p(\bar x)\,\bar x_p ;$$
--   3. the revenue of the emission charges converges to the market value of the budgets:
--   $$\sum_j\lambda_{k,j}\,G_j(x(\lambda_k))\ \longrightarrow\ \sum_j\bar\lambda_jB_j ;$$
--   4. the revenue computed from the measured emissions has the same limit:
--   $$\sum_j\lambda_{k,j}\,o_{k,j}\ \longrightarrow\ \sum_j\bar\lambda_jB_j .$$
--
--   Section 6.2 of the source evaluates pricing by the total emission and the total travel time $\sum_p\tau_p(x)x_p$. This result shows that, along decentralized trial-and-error pricing, both indicators and the regulator's revenue settle at their market-equilibrium values. The limiting revenue $\sum_j\bar\lambda_jB_j$ is exactly what the credits would raise in a tradable credit market at the clearing prices. Measurement errors do not affect these limits as long as they are summable. With $w\equiv1$ this is the common-step case.
--
--   **Formalization Note** Equilibria are taken in the sense of the shared model definition `Inst.WE` with constant emission rates `Inst.constExt g`. Continuity of $\tau$ is only required on the feasible set, and the realized flows lie in that set. Summability is Mathlib's `Summable` for the real sequence $\nu_k$.
-- source:
--   Griesbach, Harks, Klimm, Markl, Warode, Carbon Pricing in Traffic Networks, arXiv:2508.09280v2, https://arxiv.org/abs/2508.09280, Section 6.2, p. 36 (total emission and total travel time as evaluation measures); Definition 2.2, p. 9 (feasible budgets); Section 5.3, p. 33 (tradable credit schemes and market equilibria); Section 7 (Conclusion), p. 40 (several pollutants; robust pricing rules)

import Mathlib
import Definitions.hex_0e.hex_42.Def_CarbonPricingTraffic_Model

namespace CarbonPricingTraffic

/-- Under noisy multi-pollutant trial-and-error pricing with steps α w_j and summable weighted measurement errors, path travel times, the total travel time and the charge revenue (computed from true or measured emissions) converge to their values at a market equilibrium; the limiting revenue is Σ_j λ̄_j B_j. -/
theorem section_7_multi_pollutant_trial_and_error_noisy_separate_steps_travel_time_revenue_convergence (N : Inst) {J : Type} [Fintype J] [DecidableEq J]
    (τ : N.Flow → N.Flow) (hτ : ContinuousOn τ N.feasible) (μ : ℝ) (hμ : 0 < μ)
    (hsm : ∀ x ∈ N.feasible, ∀ y ∈ N.feasible,
      μ * ∑ ip, (x ip - y ip) ^ 2 ≤ ∑ ip, (τ x ip - τ y ip) * (x ip - y ip))
    (g : J → N.Path → ℝ) (B : J → ℝ) (w : J → ℝ) (hw : ∀ j, 0 < w j)
    (hfeas : ∃ y ∈ N.feasible, N.Respects (Inst.constExt g) B y)
    (α : ℝ) (hα : 0 < α) (hαC : α * ∑ j, w j * ∑ ip, g j ip ^ 2 < 2 * μ)
    (xs : (J → ℝ) → N.Flow) (hxs : ∀ l : J → ℝ, (∀ j, 0 ≤ l j) → xs l ∈ N.WE τ (Inst.constExt g) l)
    (lam : ℕ → J → ℝ) (h0 : ∀ j, 0 ≤ lam 0 j) (obs : ℕ → J → ℝ)
    (hstep : ∀ k j, lam (k + 1) j = max 0 (lam k j + α * w j * (obs k j - B j)))
    (hnoise : Summable fun k =>
      Real.sqrt (∑ j, w j * (obs k j - Inst.totalExt (Inst.constExt g) j (xs (lam k))) ^ 2)) :
    ∃ lb : J → ℝ, ∃ xb : N.Flow, (∀ j, 0 ≤ lb j) ∧ xb ∈ N.WE τ (Inst.constExt g) lb ∧
      N.Respects (Inst.constExt g) B xb ∧
      (∀ j, lb j * (Inst.totalExt (Inst.constExt g) j xb - B j) = 0) ∧
      Filter.Tendsto lam Filter.atTop (nhds lb) ∧
      (∀ ip, Filter.Tendsto (fun k => τ (xs (lam k)) ip) Filter.atTop (nhds (τ xb ip))) ∧
      Filter.Tendsto (fun k => ∑ ip, τ (xs (lam k)) ip * xs (lam k) ip) Filter.atTop
        (nhds (∑ ip, τ xb ip * xb ip)) ∧
      Filter.Tendsto (fun k => ∑ j, lam k j * Inst.totalExt (Inst.constExt g) j (xs (lam k)))
        Filter.atTop (nhds (∑ j, lb j * B j)) ∧
      Filter.Tendsto (fun k => ∑ j, lam k j * obs k j) Filter.atTop (nhds (∑ j, lb j * B j)) := by sorry

end CarbonPricingTraffic
