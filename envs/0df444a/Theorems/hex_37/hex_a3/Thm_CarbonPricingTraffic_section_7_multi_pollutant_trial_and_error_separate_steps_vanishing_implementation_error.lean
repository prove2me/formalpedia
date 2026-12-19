-- Prove2me | Theorems.hex_37.hex_a3.Thm_CarbonPricingTraffic_section_7_multi_pollutant_trial_and_error_separate_steps_vanishing_implementation_error
-- name    : CarbonPricingTraffic.section_7_multi_pollutant_trial_and_error_separate_steps_vanishing_implementation_error
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T12:51:51.465711+00:00
-- url     : https://prove2.me/theorems/37a30475-dd3d-5e1f-8c3e-1c74f6e2e780
-- title:
--   Trial-and-error pricing with vanishing implementation errors: λ_k → λ*, x(λ_k) → x*, G(x(λ_k)) → G(x*)
-- statement:
--   **Trial-and-error pricing with vanishing implementation errors: the prices converge to the equilibrium price, and the flows and emissions converge to their equilibrium values.**
--
--   Consider a traffic network with a $\mu$-strongly monotone latency map $\tau$ ($\mu>0$) and $J$ pollutants with constant emission factors $g_j$. Total emissions are $G_j(x)=\sum_{i,p}g_{j,p}x_{i,p}$ and caps are $B_j$. For $\lambda\ge0$, let $x(\lambda)$ be a Wardrop equilibrium of the priced game. Let $\lambda^*\ge0$ be an equilibrium price with flow $x^*$, so that $G_j(x^*)\le B_j$ and $\lambda^*_j(B_j-G_j(x^*))=0$. Each pollutant has a step weight $w_j>0$. Write $C_w=\sum_jw_j\|g_j\|^2$ and $\|v\|_w=\bigl(\sum_jv_j^2/w_j\bigr)^{1/2}$.
--
--   The regulator computes the update of projected trial-and-error pricing with step $\alpha>0$, but the price it actually implements may deviate from it, for example because prices are rounded to a tick size or adjusted for administrative reasons. Starting from $\lambda^0\ge0$, the implemented prices satisfy $\lambda^{k+1}\ge0$ and
--   $$\Bigl|\lambda^{k+1}_j-\max\bigl\{0,\ \lambda^k_j+\alpha w_j\bigl(G_j(x(\lambda^k))-B_j\bigr)\bigr\}\Bigr|\le\delta_{k,j}\qquad\text{for all }k,j .$$
--   Assume:
--
--   1. the emission response is $\kappa$-strongly monotone around $\lambda^*$ in the weighted norm: for all $\lambda\ge0$, $\sum_j(\lambda_j-\lambda^*_j)(G_j(x(\lambda))-G_j(x^*))\le-\kappa\|\lambda-\lambda^*\|_w^2$;
--   2. $\kappa>0$, $\alpha\kappa\le1$ and $\alpha C_w^2\le\kappa\mu^2$;
--   3. the implementation errors vanish: $\delta_{k,j}\to0$ as $k\to\infty$, for every $j$.
--
--   Then
--   $$\|\lambda^k-\lambda^*\|_w\to0,\qquad\lambda^k\to\lambda^*,\qquad x(\lambda^k)\to x^*,\qquad G_j(x(\lambda^k))\to G_j(x^*)\ \text{for every }j .$$
--
--   No rate is required for the errors to vanish: a regulator whose implementation becomes more accurate over time, for instance by refining the tick size, still reaches the equilibrium traffic pattern and emissions.
--
--   **Formalization Note** Wardrop equilibria are taken in the sense of the shared model definition `Inst.WE` with constant emission rates `Inst.constExt g`. Weighted norms are written as `Real.sqrt` of weighted sums of squares. Nonnegativity of the implemented prices is a hypothesis, since the equilibrium map $x(\cdot)$ is only assumed for nonnegative prices.
-- source:
--   Griesbach, Harks, Klimm, Markl, Warode, Carbon Pricing in Traffic Networks, arXiv:2508.09280v2, https://arxiv.org/abs/2508.09280, Section 7 (Conclusion), p. 40 (several pollutants; robust pricing rules; dynamic settings as next steps); Lemma 4.1, p. 25; Section 5.3, pp. 33-34 (market equilibria of emission-credit markets)

import Mathlib
import Definitions.hex_0e.hex_42.Def_CarbonPricingTraffic_Model

namespace CarbonPricingTraffic

/-- Under the hypotheses of the implementation-error bound with κ > 0: if the implementation errors δ_kj → 0, then ‖λ_k − λ*‖_w → 0, λ_k → λ*, x(λ_k) → x* and G_j(x(λ_k)) → G_j(x*) for every j. -/
theorem section_7_multi_pollutant_trial_and_error_separate_steps_vanishing_implementation_error (N : Inst) {J : Type} [Fintype J] [DecidableEq J]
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
    (δ : ℕ → J → ℝ) (lam : ℕ → J → ℝ) (h0 : ∀ j, 0 ≤ lam 0 j)
    (hpos : ∀ k j, 0 ≤ lam (k + 1) j)
    (himpl : ∀ k j, |lam (k + 1) j -
      max 0 (lam k j + α * w j * (Inst.totalExt (Inst.constExt g) j (xs (lam k)) - B j))| ≤ δ k j)
    (hδlim : Filter.Tendsto δ Filter.atTop (nhds 0)) :
    Filter.Tendsto (fun n => Real.sqrt (∑ j, (lam n j - ls j) ^ 2 / w j)) Filter.atTop (nhds 0) ∧
      Filter.Tendsto lam Filter.atTop (nhds ls) ∧
      Filter.Tendsto (fun k => xs (lam k)) Filter.atTop (nhds xstar) ∧
      ∀ j, Filter.Tendsto (fun k => Inst.totalExt (Inst.constExt g) j (xs (lam k))) Filter.atTop
        (nhds (Inst.totalExt (Inst.constExt g) j xstar)) := by sorry

end CarbonPricingTraffic
