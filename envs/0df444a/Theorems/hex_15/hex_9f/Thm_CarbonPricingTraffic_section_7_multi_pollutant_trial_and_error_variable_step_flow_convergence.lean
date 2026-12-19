-- Prove2me | Theorems.hex_15.hex_9f.Thm_CarbonPricingTraffic_section_7_multi_pollutant_trial_and_error_variable_step_flow_convergence
-- name    : CarbonPricingTraffic.section_7_multi_pollutant_trial_and_error_variable_step_flow_convergence
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T02:56:36.053759+00:00
-- url     : https://prove2.me/theorems/159fde75-474f-5c6f-a3d7-4251b0a686d2
-- title:
--   Variable-step multi-pollutant pricing: the flows converge
-- statement:
--   This result shows that multi-pollutant trial-and-error pricing with variable step sizes drives the traffic flow to the market-equilibrium flow. The traffic converges along the whole sequence, not only along a subsequence.
--
--   Let $\tau$ be $\mu$-strongly monotone on the set of feasible flows ($\mu>0$). There are pollutants $j\in J$ with constant emission factors $g_j\in\mathbb R^P$, total emissions $G_j(z)=\sum_pg_{j,p}z_p$, and budgets $B_j$. Write $C=\sum_j\|g_j\|^2$.
--
--   For each price vector $\lambda\ge0$, let $x(\lambda)$ be a Wardrop equilibrium for the priced costs $\tau+\sum_j\lambda_jg_j$. Let $(\lambda^*,x^*)$ be a market equilibrium:
--
--   1. $\lambda^*\ge0$ and $x^*\in\mathrm{WE}(\tau+\sum_j\lambda^*_jg_j)$;
--   2. $G_j(x^*)\le B_j$;
--   3. $\lambda^*_j\,(B_j-G_j(x^*))=0$ for all $j$.
--
--   Start from any $\lambda^0\ge0$ and choose steps $\alpha_k>0$ with $\alpha_kC\le\mu$ and $\sum_k\alpha_k=\infty$. Run the projected update
--   $$\lambda^{k+1}_j=\max\bigl\{0,\ \lambda^k_j+\alpha_k\bigl(G_j(x(\lambda^k))-B_j\bigr)\bigr\}.$$
--   Then
--   $$\|x(\lambda^k)-x^*\|^2\ \longrightarrow\ 0 .$$
--
--   The step sizes need not tend to zero; they only need to be uniformly small ($\alpha_kC\le\mu$) and not summable. This strengthens the [earlier variable-step result](p2m:theorem/b65ff933-515b-5799-91b1-19a3a3bca1ce), which gave only $\liminf_k\|x(\lambda^k)-x^*\|=0$.
--
--   **Formalization Note.** Divergence of $\sum_k\alpha_k$ is `¬ Summable α`. Emissions are `Inst.totalExt (Inst.constExt g) j`.
-- source:
--   Griesbach, Harks, Klimm, Markl, Warode, Carbon Pricing in Traffic Networks, arXiv:2508.09280v2, https://arxiv.org/abs/2508.09280, Section 7 (Conclusion), p. 40 (several pollutants; robust pricing rules); Section 5.3, pp. 33-34 (market equilibria of emission-credit markets); Lemma 4.1, p. 25

import Mathlib
import Definitions.hex_0e.hex_42.Def_CarbonPricingTraffic_Model

namespace CarbonPricingTraffic

/-- Multi-pollutant projected trial-and-error pricing with variable steps `α_k > 0`, `α_k C ≤ μ`, `Σ α_k = ∞`: the equilibrium flows converge to the market-equilibrium flow, `‖x(λ_k) − x*‖² → 0`. -/
theorem section_7_multi_pollutant_trial_and_error_variable_step_flow_convergence (N : Inst) {J : Type} [Fintype J] [DecidableEq J]
    (τ : N.Flow → N.Flow) (μ : ℝ) (hμ : 0 < μ)
    (hsm : ∀ x ∈ N.feasible, ∀ y ∈ N.feasible,
      μ * ∑ ip, (x ip - y ip) ^ 2 ≤ ∑ ip, (τ x ip - τ y ip) * (x ip - y ip))
    (g : J → N.Path → ℝ) (B : J → ℝ) (α : ℕ → ℝ) (hα : ∀ k, 0 < α k)
    (hαC : ∀ k, α k * ∑ j, ∑ ip, g j ip ^ 2 ≤ μ)
    (xs : (J → ℝ) → N.Flow) (hxs : ∀ l : J → ℝ, (∀ j, 0 ≤ l j) → xs l ∈ N.WE τ (Inst.constExt g) l)
    (ls : J → ℝ) (hls : ∀ j, 0 ≤ ls j) (xstar : N.Flow)
    (hxstar : xstar ∈ N.WE τ (Inst.constExt g) ls)
    (hB : ∀ j, Inst.totalExt (Inst.constExt g) j xstar ≤ B j)
    (hcs : ∀ j, ls j * (B j - Inst.totalExt (Inst.constExt g) j xstar) = 0)
    (lam : ℕ → J → ℝ) (h0 : ∀ j, 0 ≤ lam 0 j)
    (hstep : ∀ k j, lam (k + 1) j =
      max 0 (lam k j + α k * (Inst.totalExt (Inst.constExt g) j (xs (lam k)) - B j)))
    (hdiv : ¬ Summable α) :
    Filter.Tendsto (fun k => ∑ ip, (xs (lam k) ip - xstar ip) ^ 2) Filter.atTop (nhds 0) := by sorry

end CarbonPricingTraffic
