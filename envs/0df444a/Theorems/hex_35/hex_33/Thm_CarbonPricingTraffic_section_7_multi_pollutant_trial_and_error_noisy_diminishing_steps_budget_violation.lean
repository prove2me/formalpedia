-- Prove2me | Theorems.hex_35.hex_33.Thm_CarbonPricingTraffic_section_7_multi_pollutant_trial_and_error_noisy_diminishing_steps_budget_violation
-- name    : CarbonPricingTraffic.section_7_multi_pollutant_trial_and_error_noisy_diminishing_steps_budget_violation
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T08:48:45.357871+00:00
-- url     : https://prove2.me/theorems/353398a6-b9ad-5c6b-9de3-36e6635628df
-- title:
--   Noisy measurements, diminishing steps: averaged flow exceeds budgets by $O(1/\sqrt n)$
-- statement:
--   This result gives an explicit, horizon-free rate for the budget violation of the averaged flow in multi-pollutant trial-and-error pricing when the regulator only observes noisy emission measurements and uses the diminishing steps $\alpha_k=c/\sqrt{k+1}$. If the step-weighted measurement errors have bounded total $S$, then the step-weighted average flow is feasible and exceeds every emission budget by at most $O(1/\sqrt n)$.
--
--   Let $\tau$ be $\mu$-strongly monotone on the set $F$ of feasible flows ($\mu>0$). There are pollutants $j\in J$ with constant emission factors $g_j\in\mathbb R^P$, total emissions $G_j(z)=\sum_pg_{j,p}z_p$, and budgets $B_j$. Write $C=\sum_j\|g_j\|^2$.
--
--   For each price vector $\lambda\ge0$, let $x(\lambda)$ be a Wardrop equilibrium for the priced costs $\tau+\sum_j\lambda_jg_j$. Let $(\lambda^*,x^*)$ be a market equilibrium:
--
--   1. $\lambda^*\ge0$ and $x^*\in\mathrm{WE}(\tau+\sum_j\lambda^*_jg_j)$;
--   2. $G_j(x^*)\le B_j$;
--   3. $\lambda^*_j(B_j-G_j(x^*))=0$ for all $j$.
--
--   Let $c>0$ with $cC\le2\mu$. In round $k$ the regulator observes an emission vector $o^k\in\mathbb R^J$ (a noisy measurement of $G(x(\lambda^k))$) and runs the projected update from any $\lambda^0\ge0$,
--   $$\lambda^{k+1}_j=\max\Bigl\{0,\ \lambda^k_j+\frac{c}{\sqrt{k+1}}\bigl(o^k_j-B_j\bigr)\Bigr\}.$$
--   Assume the measurement errors satisfy, for every $n$,
--   $$\sum_{k=0}^{n-1}\frac{c}{\sqrt{k+1}}\,\bigl\|o^k-G(x(\lambda^k))\bigr\|\ \le\ S .$$
--   For $n\ge1$ let $A_n=\sum_{k=0}^{n-1}\alpha_k$ and $\bar x^n=\frac1{A_n}\sum_{k=0}^{n-1}\alpha_k\,x(\lambda^k)$. Then $\bar x^n\in F$, and for every pollutant $j$,
--   $$G_j(\bar x^n)-B_j\ \le\ \frac{2\bigl(\|\lambda^0-\lambda^*\|+S\bigr)}{c\sqrt n}.$$
--
--   This is the robust counterpart of the budget part of the diminishing-step primal rate: with exact measurements ($S=0$) it recovers the bound $2\|\lambda^0-\lambda^*\|/(c\sqrt n)$. The averaged traffic pattern therefore meets every emission cap up to a vanishing excess, even though the prices are driven by noisy measurements.
--
--   **Formalization Note.** Norms are Euclidean, written as `Real.sqrt` of sums of squares. Emissions are `Inst.totalExt (Inst.constExt g) j`. The equilibrium selection $x(\cdot)$ is an arbitrary function with $x(\lambda)\in\mathrm{WE}(\lambda)$ for all $\lambda\ge0$. The observations are an arbitrary sequence `obs`. The step-weighted average is written coordinatewise with weights `c / Real.sqrt ((k : ℝ) + 1)`.
-- source:
--   Griesbach, Harks, Klimm, Markl, Warode, Carbon Pricing in Traffic Networks, arXiv:2508.09280v2, https://arxiv.org/abs/2508.09280, Section 7 (Conclusion), p. 40 (several pollutants; robust pricing rules); Section 5.3, pp. 33-34 (market equilibria of emission-credit markets)

import Mathlib
import Definitions.hex_0e.hex_42.Def_CarbonPricingTraffic_Model

namespace CarbonPricingTraffic

/-- Multi-pollutant trial-and-error pricing from noisy emission observations `obs` with diminishing steps `α_k = c / √(k+1)`, `c C ≤ 2μ`, and step-weighted observation errors `Σ_{k<n} α_k ‖obs_k − G(x(λᵏ))‖ ≤ S`: for every `n ≥ 1` the step-weighted average flow `x̄ⁿ` is feasible and `G_j(x̄ⁿ) − B_j ≤ 2 (‖λ⁰ − λ*‖ + S) / (c √n)` for every pollutant `j` (Griesbach et al., arXiv:2508.09280v2: Lemma 4.1, p. 25; Section 5.3, pp. 33–34; Section 7, p. 40). -/
theorem section_7_multi_pollutant_trial_and_error_noisy_diminishing_steps_budget_violation (N : Inst) {J : Type} [Fintype J] [DecidableEq J]
    (τ : N.Flow → N.Flow) (μ : ℝ) (hμ : 0 < μ)
    (hsm : ∀ x ∈ N.feasible, ∀ y ∈ N.feasible,
      μ * ∑ ip, (x ip - y ip) ^ 2 ≤ ∑ ip, (τ x ip - τ y ip) * (x ip - y ip))
    (g : J → N.Path → ℝ) (B : J → ℝ)
    (xs : (J → ℝ) → N.Flow) (hxs : ∀ l : J → ℝ, (∀ j, 0 ≤ l j) → xs l ∈ N.WE τ (Inst.constExt g) l)
    (ls : J → ℝ) (hls : ∀ j, 0 ≤ ls j) (xstar : N.Flow)
    (hxstar : xstar ∈ N.WE τ (Inst.constExt g) ls)
    (hB : ∀ j, Inst.totalExt (Inst.constExt g) j xstar ≤ B j)
    (hcs : ∀ j, ls j * (B j - Inst.totalExt (Inst.constExt g) j xstar) = 0)
    (c : ℝ) (hc : 0 < c) (hcC : c * (∑ j, ∑ ip, g j ip ^ 2) ≤ 2 * μ)
    (lam : ℕ → J → ℝ) (h0 : ∀ j, 0 ≤ lam 0 j) (obs : ℕ → J → ℝ)
    (hstep : ∀ k j, lam (k + 1) j =
      max 0 (lam k j + c / Real.sqrt ((k : ℝ) + 1) * (obs k j - B j)))
    (S : ℝ) (hS : ∀ n, ∑ k ∈ Finset.range n, c / Real.sqrt ((k : ℝ) + 1) *
        Real.sqrt (∑ j, (obs k j - Inst.totalExt (Inst.constExt g) j (xs (lam k))) ^ 2) ≤ S) :
    ∀ n : ℕ, 0 < n →
      let A := ∑ k ∈ Finset.range n, c / Real.sqrt ((k : ℝ) + 1)
      let xbar : N.Flow := fun ip =>
        (∑ k ∈ Finset.range n, c / Real.sqrt ((k : ℝ) + 1) * xs (lam k) ip) / A
      xbar ∈ N.feasible ∧
      ∀ j, Inst.totalExt (Inst.constExt g) j xbar - B j ≤
        2 * (Real.sqrt (∑ j, (lam 0 j - ls j) ^ 2) + S) / (c * Real.sqrt n) := by sorry

end CarbonPricingTraffic
