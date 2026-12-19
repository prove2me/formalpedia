-- Prove2me | Theorems.hex_00.hex_92.Thm_CarbonPricingTraffic_section_7_multi_pollutant_residual_error_bound
-- name    : CarbonPricingTraffic.section_7_multi_pollutant_residual_error_bound
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T05:08:54.685347+00:00
-- url     : https://prove2.me/theorems/0092984e-8242-54d9-99f1-54123c5d3ead
-- title:
--   Multi-pollutant pricing: the one-step residual certifies the price error
-- statement:
--   **Multi-pollutant trial-and-error pricing: the one-step residual certifies the price error.**
--
--   Consider a traffic network with a $\mu$-strongly monotone latency map $\tau$ ($\mu>0$) and $J$ pollutants with constant emission factors $g_j$. Total emissions are $G_j(x)=\sum_{i,p}g_{j,p}x_{i,p}$ and caps are $B_j$. For $\lambda\ge0$, let $x(\lambda)$ be a Wardrop equilibrium of the priced game. Let $\lambda^*\ge0$ be an equilibrium price with flow $x^*$, so that $G_j(x^*)\le B_j$ and $\lambda^*_j(B_j-G_j(x^*))=0$. Write $C=\sum_j\|g_j\|^2$.
--
--   For a step $\alpha>0$, define the trial-and-error map
--   $$P(\lambda)_j=\max\bigl\{0,\ \lambda_j+\alpha\,(G_j(x(\lambda))-B_j)\bigr\}.$$
--   Assume the emission response is $\kappa$-strongly monotone around $\lambda^*$: for all $\lambda\ge0$,
--   $$\sum_j(\lambda_j-\lambda^*_j)(G_j(x(\lambda))-G_j(x^*))\le-\kappa\|\lambda-\lambda^*\|^2 .$$
--   Also assume $\alpha\kappa\le1$ and $\alpha C^2\le\kappa\mu^2$. Then, with $q=\sqrt{1-\alpha\kappa}$, for every price vector $\lambda\ge0$,
--   $$(1-q)\,\|\lambda-\lambda^*\|\ \le\ \|\lambda-P(\lambda)\| .$$
--
--   The residual $\|\lambda-P(\lambda)\|$ is computable from the emissions observed at $\lambda$ alone. When $\kappa>0$ we have $q<1$, so the inequality gives the a-posteriori bound $\|\lambda-\lambda^*\|\le\|\lambda-P(\lambda)\|/(1-q)$. Unlike a certificate based on $\|G(x(\lambda))-B\|$, this one requires no assumption on which caps bind. It provides a principled stopping rule for the trial-and-error scheme of Section 7: stop as soon as the price update moves the prices by at most $(1-q)\varepsilon$.
--
--   **Formalization Note** Norms are Euclidean, written as square roots of sums of squares. Wardrop equilibria are taken in the sense of the shared model definition `Inst.WE` with constant emission rates `Inst.constExt g`.
-- source:
--   Griesbach, Harks, Klimm, Markl, Warode, Carbon Pricing in Traffic Networks, arXiv:2508.09280v2, https://arxiv.org/abs/2508.09280, Section 7 (Conclusion), p. 40 (several pollutants; robust pricing rules); Section 5.3, pp. 33-34 (market equilibria of emission-credit markets)

import Mathlib
import Definitions.hex_0e.hex_42.Def_CarbonPricingTraffic_Model

namespace CarbonPricingTraffic

/-- One-step residual certifies the price error: under the hypotheses of the multi-pollutant linear rate, for every `λ ≥ 0`, `(1 − √(1 − α κ)) ‖λ − λ*‖ ≤ ‖λ − P(λ)‖` where `P(λ)_j = max(0, λ_j + α (G_j(x(λ)) − B_j))`. -/
theorem section_7_multi_pollutant_residual_error_bound (N : Inst) {J : Type} [Fintype J] [DecidableEq J]
    (τ : N.Flow → N.Flow) (μ : ℝ) (hμ : 0 < μ)
    (hsm : ∀ x ∈ N.feasible, ∀ y ∈ N.feasible,
      μ * ∑ ip, (x ip - y ip) ^ 2 ≤ ∑ ip, (τ x ip - τ y ip) * (x ip - y ip))
    (g : J → N.Path → ℝ) (B : J → ℝ)
    (xs : (J → ℝ) → N.Flow) (hxs : ∀ l : J → ℝ, (∀ j, 0 ≤ l j) → xs l ∈ N.WE τ (Inst.constExt g) l)
    (ls : J → ℝ) (hls : ∀ j, 0 ≤ ls j) (xstar : N.Flow)
    (hxstar : xstar ∈ N.WE τ (Inst.constExt g) ls)
    (hB : ∀ j, Inst.totalExt (Inst.constExt g) j xstar ≤ B j)
    (hcs : ∀ j, ls j * (B j - Inst.totalExt (Inst.constExt g) j xstar) = 0)
    (κ : ℝ)
    (hκ : ∀ l : J → ℝ, (∀ j, 0 ≤ l j) →
      ∑ j, (l j - ls j) * (Inst.totalExt (Inst.constExt g) j (xs l) -
        Inst.totalExt (Inst.constExt g) j xstar) ≤ -(κ * ∑ j, (l j - ls j) ^ 2))
    (α : ℝ) (hα : 0 < α) (hακ : α * κ ≤ 1)
    (hαC : α * (∑ j, ∑ ip, g j ip ^ 2) ^ 2 ≤ κ * μ ^ 2)
    (l : J → ℝ) (hl : ∀ j, 0 ≤ l j) :
    (1 - Real.sqrt (1 - α * κ)) * Real.sqrt (∑ j, (l j - ls j) ^ 2) ≤
      Real.sqrt (∑ j, (l j - max 0 (l j + α * (Inst.totalExt (Inst.constExt g) j (xs l) - B j))) ^ 2) := by sorry

end CarbonPricingTraffic
