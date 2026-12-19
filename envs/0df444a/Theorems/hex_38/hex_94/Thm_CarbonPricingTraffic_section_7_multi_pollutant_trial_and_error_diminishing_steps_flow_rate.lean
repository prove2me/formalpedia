-- Prove2me | Theorems.hex_38.hex_94.Thm_CarbonPricingTraffic_section_7_multi_pollutant_trial_and_error_diminishing_steps_flow_rate
-- name    : CarbonPricingTraffic.section_7_multi_pollutant_trial_and_error_diminishing_steps_flow_rate
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T08:34:18.812455+00:00
-- url     : https://prove2.me/theorems/38948216-dd45-5665-ab27-5b546c52a3a1
-- title:
--   Diminishing steps $c/\sqrt{k+1}$: average and best-iterate flows within $O(1/\sqrt n)$
-- statement:
--   This result gives explicit, horizon-free rates for the equilibrium flows of multi-pollutant trial-and-error pricing with the diminishing steps $\alpha_k=c/\sqrt{k+1}$. Both the step-weighted average flow and the best flow among the first $n$ rounds are within squared distance $O(1/\sqrt n)$ of the market equilibrium flow.
--
--   Let $\tau$ be $\mu$-strongly monotone on the set $F$ of feasible flows ($\mu>0$). There are pollutants $j\in J$ with constant emission factors $g_j\in\mathbb R^P$, total emissions $G_j(z)=\sum_pg_{j,p}z_p$, and budgets $B_j$. Write $C=\sum_j\|g_j\|^2$.
--
--   For each price vector $\lambda\ge0$, let $x(\lambda)$ be a Wardrop equilibrium for the priced costs $\tau+\sum_j\lambda_jg_j$. Let $(\lambda^*,x^*)$ be a market equilibrium:
--
--   1. $\lambda^*\ge0$ and $x^*\in\mathrm{WE}(\tau+\sum_j\lambda^*_jg_j)$;
--   2. $G_j(x^*)\le B_j$;
--   3. $\lambda^*_j(B_j-G_j(x^*))=0$ for all $j$.
--
--   Let $c>0$ with $cC\le\mu$, and run the projected update with steps $\alpha_k=c/\sqrt{k+1}$ from any $\lambda^0\ge0$,
--   $$\lambda^{k+1}_j=\max\Bigl\{0,\ \lambda^k_j+\frac{c}{\sqrt{k+1}}\bigl(G_j(x(\lambda^k))-B_j\bigr)\Bigr\}.$$
--   For $n\ge1$ let $A_n=\sum_{k=0}^{n-1}\alpha_k$ and $\bar x^n=\frac1{A_n}\sum_{k=0}^{n-1}\alpha_k\,x(\lambda^k)$. Then:
--
--   1. the averaged flow satisfies
--   $$\|\bar x^n-x^*\|^2\ \le\ \frac{\|\lambda^0-\lambda^*\|^2}{\mu c\sqrt n};$$
--   2. some round $k<n$ satisfies
--   $$\|x(\lambda^k)-x^*\|^2\ \le\ \frac{\|\lambda^0-\lambda^*\|^2}{\mu c\sqrt n}.$$
--
--   The equilibrium flow $x^*$ is unique by strong monotonicity, so these bounds measure how fast the traffic pattern induced by the prices approaches the regulated equilibrium. The rate holds at every round without knowing the horizon.
--
--   **Formalization Note.** Norms are Euclidean, written as sums of squares. Emissions are `Inst.totalExt (Inst.constExt g) j`. The equilibrium selection $x(\cdot)$ is an arbitrary function with $x(\lambda)\in\mathrm{WE}(\lambda)$ for all $\lambda\ge0$. The step-weighted average is written coordinatewise with weights `c / Real.sqrt ((k : ℝ) + 1)`.
-- source:
--   Griesbach, Harks, Klimm, Markl, Warode, Carbon Pricing in Traffic Networks, arXiv:2508.09280v2, https://arxiv.org/abs/2508.09280, Section 7 (Conclusion), p. 40 (several pollutants; robust pricing rules); Section 5.3, pp. 33-34 (market equilibria of emission-credit markets)

import Mathlib
import Definitions.hex_0e.hex_42.Def_CarbonPricingTraffic_Model

namespace CarbonPricingTraffic

/-- Multi-pollutant trial-and-error pricing with diminishing steps `α_k = c / √(k+1)`, `c C ≤ μ`: for every `n ≥ 1`, the step-weighted average flow satisfies `‖x̄ⁿ − x*‖² ≤ ‖λ⁰ − λ*‖² / (μ c √n)`, and some round `k < n` satisfies `‖x(λᵏ) − x*‖² ≤ ‖λ⁰ − λ*‖² / (μ c √n)` (Griesbach et al., arXiv:2508.09280v2: Lemma 4.1, p. 25; Section 5.3, pp. 33–34; Section 7, p. 40). -/
theorem section_7_multi_pollutant_trial_and_error_diminishing_steps_flow_rate (N : Inst) {J : Type} [Fintype J] [DecidableEq J]
    (τ : N.Flow → N.Flow) (μ : ℝ) (hμ : 0 < μ)
    (hsm : ∀ x ∈ N.feasible, ∀ y ∈ N.feasible,
      μ * ∑ ip, (x ip - y ip) ^ 2 ≤ ∑ ip, (τ x ip - τ y ip) * (x ip - y ip))
    (g : J → N.Path → ℝ) (B : J → ℝ)
    (xs : (J → ℝ) → N.Flow) (hxs : ∀ l : J → ℝ, (∀ j, 0 ≤ l j) → xs l ∈ N.WE τ (Inst.constExt g) l)
    (ls : J → ℝ) (hls : ∀ j, 0 ≤ ls j) (xstar : N.Flow)
    (hxstar : xstar ∈ N.WE τ (Inst.constExt g) ls)
    (hB : ∀ j, Inst.totalExt (Inst.constExt g) j xstar ≤ B j)
    (hcs : ∀ j, ls j * (B j - Inst.totalExt (Inst.constExt g) j xstar) = 0)
    (c : ℝ) (hc : 0 < c) (hcC : c * (∑ j, ∑ ip, g j ip ^ 2) ≤ μ)
    (lam : ℕ → J → ℝ) (h0 : ∀ j, 0 ≤ lam 0 j)
    (hstep : ∀ k j, lam (k + 1) j =
      max 0 (lam k j + c / Real.sqrt ((k : ℝ) + 1) *
        (Inst.totalExt (Inst.constExt g) j (xs (lam k)) - B j))) :
    ∀ n : ℕ, 0 < n →
      let A := ∑ k ∈ Finset.range n, c / Real.sqrt ((k : ℝ) + 1)
      let xbar : N.Flow := fun ip =>
        (∑ k ∈ Finset.range n, c / Real.sqrt ((k : ℝ) + 1) * xs (lam k) ip) / A
      ∑ ip, (xbar ip - xstar ip) ^ 2 ≤ (∑ j, (lam 0 j - ls j) ^ 2) / (μ * c * Real.sqrt n) ∧
      ∃ k < n, ∑ ip, (xs (lam k) ip - xstar ip) ^ 2 ≤
        (∑ j, (lam 0 j - ls j) ^ 2) / (μ * c * Real.sqrt n) := by sorry

end CarbonPricingTraffic
