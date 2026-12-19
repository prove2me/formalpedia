-- Prove2me | Theorems.hex_29.hex_c1.Thm_CarbonPricingTraffic_section_7_multi_pollutant_trial_and_error_separate_steps_measurement_bias
-- name    : CarbonPricingTraffic.section_7_multi_pollutant_trial_and_error_separate_steps_measurement_bias
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T11:07:39.13948+00:00
-- url     : https://prove2.me/theorems/29c1c53e-6982-58d7-93ff-8162b8848eee
-- title:
--   Systematic measurement bias shifts the outcome of trial-and-error pricing one-for-one
-- statement:
--   **A systematic measurement bias shifts the outcome of trial-and-error pricing by exactly the bias: over-measurement causes over-abatement, under-measurement causes a cap violation of the same size.**
--
--   Let $\tau$ be continuous and $\mu$-strongly monotone on the set $F$ of feasible flows ($\mu>0$). There are pollutants $j\in J$ with constant per-unit emission factors $g_j\in\mathbb R^P$, total emissions $G_j(z)=\sum_pg_{j,p}z_p$, and budgets $B_j$. For every price vector $l\ge0$ fix an equilibrium $x(l)\in\mathrm{WE}(\tau+\sum_jl_jg_j)$.
--
--   The regulator's measurements carry a constant systematic bias $b_j\in\mathbb R$:
--   $$o_{k,j}=G_j(x(\lambda_k))+b_j .$$
--   Each pollutant has its own step size $\alpha_j>0$, and from any $\lambda_0\ge0$ the regulator runs
--   $$\lambda_{k+1,j}=\max\big(0,\ \lambda_{k,j}+\alpha_j(o_{k,j}-B_j)\big),\qquad\sum_j\alpha_j\|g_j\|^2<2\mu .$$
--   Assume the shifted budget $B-b$ is feasible, i.e. some feasible flow $y$ has $G_j(y)\le B_j-b_j$ for all $j$. Then there is a market equilibrium $(\bar\lambda,\bar x)$ for the shifted budget, with $\bar\lambda\ge0$, $\bar x\in\mathrm{WE}(\tau+\sum_j\bar\lambda_jg_j)$, $G_j(\bar x)\le B_j-b_j$ and $\bar\lambda_j\big(G_j(\bar x)-(B_j-b_j)\big)=0$, such that $\lambda_k\to\bar\lambda$ and:
--
--   1. the true emissions converge, $G_j(x(\lambda_k))\to G_j(\bar x)\le B_j-b_j$;
--   2. the measurements converge, $o_{k,j}\to G_j(\bar x)+b_j\le B_j$;
--   3. if $\bar\lambda_j>0$, then $G_j(x(\lambda_k))\to B_j-b_j$ and $o_{k,j}\to B_j$.
--
--   So the measured emissions always appear compliant in the limit, and appear exactly at the cap when the pollutant is priced. The true emissions, however, settle at $B_j-b_j$. A regulator who overestimates emissions ($b_j>0$) forces an unnecessary reduction of $b_j$. One who underestimates them ($b_j<0$) lets true emissions exceed the cap by $|b_j|$. The bias therefore passes one-for-one into the outcome, and calibration of the measurement matters as much as the pricing rule.
--
--   **Formalization Note** Equilibria are taken in the sense of the shared model definition `Inst.WE` with constant emission rates `Inst.constExt g`; feasibility of the shifted budget is `Inst.Respects` with budget `B - b`.
-- source:
--   Griesbach, Harks, Klimm, Markl, Warode, Carbon Pricing in Traffic Networks, arXiv:2508.09280v2, https://arxiv.org/abs/2508.09280, Section 7 (Conclusion), p. 40 (pricing rules robust to uncertain emission parameters; several pollutants); Section 6.1, p. 36 (edge length used as a proxy for emissions); Definition 2.2, p. 9 (feasible budgets); Section 5.3, p. 33 (market equilibria of tradable credit schemes)

import Mathlib
import Definitions.hex_0e.hex_42.Def_CarbonPricingTraffic_Model

namespace CarbonPricingTraffic

/-- With measurements biased by a constant b_j, trial-and-error pricing with steps α_j converges to a market equilibrium for the shifted budget B − b: true emissions settle at most at (exactly at, if priced) B_j − b_j while measurements settle at most at (exactly at) B_j. -/
theorem section_7_multi_pollutant_trial_and_error_separate_steps_measurement_bias (N : Inst) {J : Type} [Fintype J] [DecidableEq J]
    (τ : N.Flow → N.Flow) (hτ : ContinuousOn τ N.feasible) (μ : ℝ) (hμ : 0 < μ)
    (hsm : ∀ x ∈ N.feasible, ∀ y ∈ N.feasible,
      μ * ∑ ip, (x ip - y ip) ^ 2 ≤ ∑ ip, (τ x ip - τ y ip) * (x ip - y ip))
    (g : J → N.Path → ℝ) (B : J → ℝ) (b : J → ℝ)
    (hfeas : ∃ y ∈ N.feasible, N.Respects (Inst.constExt g) (fun j => B j - b j) y)
    (α : J → ℝ) (hα : ∀ j, 0 < α j) (hαC : ∑ j, α j * ∑ ip, g j ip ^ 2 < 2 * μ)
    (xs : (J → ℝ) → N.Flow) (hxs : ∀ l : J → ℝ, (∀ j, 0 ≤ l j) → xs l ∈ N.WE τ (Inst.constExt g) l)
    (lam : ℕ → J → ℝ) (h0 : ∀ j, 0 ≤ lam 0 j) (obs : ℕ → J → ℝ)
    (hobs : ∀ k j, obs k j = Inst.totalExt (Inst.constExt g) j (xs (lam k)) + b j)
    (hstep : ∀ k j, lam (k + 1) j = max 0 (lam k j + α j * (obs k j - B j))) :
    ∃ lb : J → ℝ, ∃ xb : N.Flow, (∀ j, 0 ≤ lb j) ∧ xb ∈ N.WE τ (Inst.constExt g) lb ∧
      (∀ j, Inst.totalExt (Inst.constExt g) j xb ≤ B j - b j) ∧
      (∀ j, lb j * (Inst.totalExt (Inst.constExt g) j xb - (B j - b j)) = 0) ∧
      Filter.Tendsto lam Filter.atTop (nhds lb) ∧
      (∀ j, Filter.Tendsto (fun k => Inst.totalExt (Inst.constExt g) j (xs (lam k)))
        Filter.atTop (nhds (Inst.totalExt (Inst.constExt g) j xb))) ∧
      (∀ j, Filter.Tendsto (fun k => obs k j) Filter.atTop
        (nhds (Inst.totalExt (Inst.constExt g) j xb + b j))) ∧
      (∀ j, 0 < lb j → Filter.Tendsto (fun k => Inst.totalExt (Inst.constExt g) j (xs (lam k)))
        Filter.atTop (nhds (B j - b j))) ∧
      (∀ j, 0 < lb j → Filter.Tendsto (fun k => obs k j) Filter.atTop (nhds (B j))) := by sorry

end CarbonPricingTraffic
