-- Prove2me | Theorems.hex_2d.hex_09.Thm_CarbonPricingTraffic_section_7_multi_pollutant_trial_and_error_separate_steps_moving_floor_convergence
-- name    : CarbonPricingTraffic.section_7_multi_pollutant_trial_and_error_separate_steps_moving_floor_convergence
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T12:18:54.450738+00:00
-- url     : https://prove2.me/theorems/2d0929d2-8dc4-5a4f-aacc-82339368a092
-- title:
--   Trial-and-error pricing with a phased-out price floor: if f_k → 0, then λ_k → λ*
-- statement:
--   **Trial-and-error pricing with a phased-out price floor: if the period-$k$ floors tend to zero, the prices converge to the equilibrium price.**
--
--   Consider a traffic network with a $\mu$-strongly monotone latency map $\tau$ ($\mu>0$) and $J$ pollutants with constant emission factors $g_j$. Total emissions are $G_j(x)=\sum_{i,p}g_{j,p}x_{i,p}$ and caps are $B_j$. For $\lambda\ge0$, let $x(\lambda)$ be a Wardrop equilibrium of the priced game. Let $\lambda^*\ge0$ be an equilibrium price with flow $x^*$, so that $G_j(x^*)\le B_j$ and $\lambda^*_j(B_j-G_j(x^*))=0$. Each pollutant has a step weight $w_j>0$. Write $C_w=\sum_jw_j\|g_j\|^2$ and $\|v\|_w=\bigl(\sum_jv_j^2/w_j\bigr)^{1/2}$.
--
--   In period $k$ the regulator imposes a price floor $f_{k,j}\ge0$ (for instance a minimum price that is later phased out) instead of the floor $0$ of projected pricing. Starting from $\lambda^0\ge0$,
--   $$\lambda^{k+1}_j=\max\bigl\{f_{k,j},\ \lambda^k_j+\alpha w_j\bigl(G_j(x(\lambda^k))-B_j\bigr)\bigr\},\qquad\alpha>0 .$$
--   Assume:
--
--   1. the emission response is $\kappa$-strongly monotone around $\lambda^*$ in the weighted norm: for all $\lambda\ge0$, $\sum_j(\lambda_j-\lambda^*_j)(G_j(x(\lambda))-G_j(x^*))\le-\kappa\|\lambda-\lambda^*\|_w^2$;
--   2. $\kappa>0$, $\alpha\kappa\le1$ and $\alpha C_w^2\le\kappa\mu^2$;
--   3. the floors are phased out: $f_{k,j}\to0$ as $k\to\infty$, for every $j$.
--
--   Then
--   $$\|\lambda^k-\lambda^*\|_w\to0\qquad\text{and}\qquad\lambda^k_j\to\lambda^*_j\ \text{for every }j .$$
--
--   No rate is required for the floors to vanish: a temporary minimum price that is withdrawn arbitrarily slowly leaves the long-run prices unchanged, and they still settle at the equilibrium of the cap-based scheme.
--
--   **Formalization Note** Wardrop equilibria are taken in the sense of the shared model definition `Inst.WE` with constant emission rates `Inst.constExt g`. Weighted norms are written as `Real.sqrt` of weighted sums of squares; $f_k\to0$ is `Filter.Tendsto` in the product topology on $\mathbb R^J$.
-- source:
--   Griesbach, Harks, Klimm, Markl, Warode, Carbon Pricing in Traffic Networks, arXiv:2508.09280v2, https://arxiv.org/abs/2508.09280, Section 7 (Conclusion), p. 40 (several pollutants; robust pricing rules; dynamic settings as next steps); Lemma 4.1, p. 25; Section 5.3, pp. 33-34 (market equilibria of emission-credit markets)

import Mathlib
import Definitions.hex_0e.hex_42.Def_CarbonPricingTraffic_Model

namespace CarbonPricingTraffic

/-- Projected trial-and-error pricing floored at f_k ≥ 0 in period k, under the hypotheses of the moving-floor bound with κ > 0: if f_k → 0, then ‖λ_k − λ*‖_w → 0 and λ_k → λ*. -/
theorem section_7_multi_pollutant_trial_and_error_separate_steps_moving_floor_convergence (N : Inst) {J : Type} [Fintype J] [DecidableEq J]
    (τ : N.Flow → N.Flow) (μ : ℝ) (hμ : 0 < μ)
    (hsm : ∀ x ∈ N.feasible, ∀ y ∈ N.feasible,
      μ * ∑ ip, (x ip - y ip) ^ 2 ≤ ∑ ip, (τ x ip - τ y ip) * (x ip - y ip))
    (g : J → N.Path → ℝ) (B : J → ℝ) (w : J → ℝ) (hw : ∀ j, 0 < w j)
    (xs : (J → ℝ) → N.Flow) (hxs : ∀ l : J → ℝ, (∀ j, 0 ≤ l j) → xs l ∈ N.WE τ (Inst.constExt g) l)
    (ls : J → ℝ) (hls : ∀ j, 0 ≤ ls j) (xstar : N.Flow)
    (hxstar : xstar ∈ N.WE τ (Inst.constExt g) ls)
    (hB : ∀ j, Inst.totalExt (Inst.constExt g) j xstar ≤ B j)
    (hcs : ∀ j, ls j * (B j - Inst.totalExt (Inst.constExt g) j xstar) = 0)
    (κ : ℝ)
    (hκ : ∀ l : J → ℝ, (∀ j, 0 ≤ l j) →
      ∑ j, (l j - ls j) * (Inst.totalExt (Inst.constExt g) j (xs l) -
        Inst.totalExt (Inst.constExt g) j xstar) ≤ -(κ * ∑ j, (l j - ls j) ^ 2 / w j))
    (α : ℝ) (hα : 0 < α) (hκ0 : 0 < κ) (hακ : α * κ ≤ 1)
    (hαC : α * (∑ j, w j * ∑ ip, g j ip ^ 2) ^ 2 ≤ κ * μ ^ 2)
    (f : ℕ → J → ℝ) (hf : ∀ k j, 0 ≤ f k j)
    (lam : ℕ → J → ℝ) (h0 : ∀ j, 0 ≤ lam 0 j)
    (hstep : ∀ k j, lam (k + 1) j = max (f k j)
      (lam k j + α * w j * (Inst.totalExt (Inst.constExt g) j (xs (lam k)) - B j)))
    (hflim : Filter.Tendsto f Filter.atTop (nhds 0)) :
    Filter.Tendsto (fun n => Real.sqrt (∑ j, (lam n j - ls j) ^ 2 / w j)) Filter.atTop (nhds 0) ∧
      Filter.Tendsto lam Filter.atTop (nhds ls) := by sorry

end CarbonPricingTraffic
