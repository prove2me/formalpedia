-- Prove2me | Theorems.hex_1d.hex_ea.Thm_CarbonPricingTraffic_section_7_multi_pollutant_trial_and_error_separate_steps_update_decay
-- name    : CarbonPricingTraffic.section_7_multi_pollutant_trial_and_error_separate_steps_update_decay
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T10:27:11.461673+00:00
-- url     : https://prove2.me/theorems/1dea9b83-7def-5c33-b529-183fbcd16d5a
-- title:
--   Multi-pollutant pricing with weighted steps: the price updates shrink geometrically
-- statement:
--   **Multi-pollutant trial-and-error pricing with weighted steps: the price updates shrink geometrically.**
--
--   Consider a traffic network with a $\mu$-strongly monotone latency map $\tau$ ($\mu>0$) and $J$ pollutants with constant emission factors $g_j$. Total emissions are $G_j(x)=\sum_{i,p}g_{j,p}x_{i,p}$ and caps are $B_j$. For $\lambda\ge0$, let $x(\lambda)$ be a Wardrop equilibrium of the priced game. Let $\lambda^*\ge0$ be an equilibrium price with flow $x^*$, so that $G_j(x^*)\le B_j$ and $\lambda^*_j(B_j-G_j(x^*))=0$. Each pollutant has a step weight $w_j>0$. Write $C_w=\sum_jw_j\|g_j\|^2$ and $\|v\|_w=\bigl(\sum_jv_j^2/w_j\bigr)^{1/2}$.
--
--   Starting from $\lambda^0\ge0$, run the projected trial-and-error update
--   $$\lambda^{k+1}_j=\max\{0,\ \lambda^k_j+\alpha w_j(G_j(x(\lambda^k))-B_j)\},\qquad\alpha>0 .$$
--   Assume:
--
--   1. the emission response is $\kappa$-strongly monotone around $\lambda^*$ in the weighted norm: for all $\lambda\ge0$, $\sum_j(\lambda_j-\lambda^*_j)(G_j(x(\lambda))-G_j(x^*))\le-\kappa\|\lambda-\lambda^*\|_w^2$;
--   2. $\alpha\kappa\le1$ and $\alpha C_w^2\le\kappa\mu^2$.
--
--   Then, with $q=\sqrt{1-\alpha\kappa}$, for every $n$,
--   $$\|\lambda^n-\lambda^{n+1}\|_w\le(1+q)\,q^n\,\|\lambda^0-\lambda^*\|_w .$$
--
--   The size of each price update is exactly the residual used in the residual-based stopping rule. This bound therefore shows that the weighted rule "stop once $\|\lambda^n-\lambda^{n+1}\|_w\le(1-q)\varepsilon$" fires after $O\bigl(\tfrac1{\alpha\kappa}\log\tfrac{\|\lambda^0-\lambda^*\|_w}{\varepsilon}\bigr)$ rounds when $\kappa>0$. With $w\equiv1$ this is the update-decay bound for a common step.
--
--   **Formalization Note** Weighted norms are written as square roots of weighted sums of squares. The step for pollutant $j$ is `α * w j`. Wardrop equilibria are taken in the sense of the shared model definition `Inst.WE` with constant emission rates `Inst.constExt g`.
-- source:
--   Griesbach, Harks, Klimm, Markl, Warode, Carbon Pricing in Traffic Networks, arXiv:2508.09280v2, https://arxiv.org/abs/2508.09280, Section 7 (Conclusion), p. 40 (several pollutants; robust pricing rules); Section 5.3, pp. 33-34 (market equilibria of emission-credit markets)

import Mathlib
import Definitions.hex_0e.hex_42.Def_CarbonPricingTraffic_Model

namespace CarbonPricingTraffic

/-- Geometric decay of the price updates under weighted steps `α w_j`: under the hypotheses of the weighted linear rate (`α κ ≤ 1`, `α C_w² ≤ κ μ²`, weighted response modulus `κ`), `‖λ_n − λ_{n+1}‖_w ≤ (1 + q) q^n ‖λ_0 − λ*‖_w` with `q = √(1 − α κ)` (Griesbach et al., arXiv:2508.09280v2: Lemma 4.1, p. 25; Section 5.3, pp. 33–34; Section 7, p. 40). -/
theorem section_7_multi_pollutant_trial_and_error_separate_steps_update_decay (N : Inst) {J : Type} [Fintype J] [DecidableEq J]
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
    (α : ℝ) (hα : 0 < α) (hακ : α * κ ≤ 1)
    (hαC : α * (∑ j, w j * ∑ ip, g j ip ^ 2) ^ 2 ≤ κ * μ ^ 2)
    (lam : ℕ → J → ℝ) (h0 : ∀ j, 0 ≤ lam 0 j)
    (hstep : ∀ k j, lam (k + 1) j =
      max 0 (lam k j + α * w j * (Inst.totalExt (Inst.constExt g) j (xs (lam k)) - B j))) :
    ∀ n, Real.sqrt (∑ j, (lam n j - lam (n + 1) j) ^ 2 / w j) ≤
      (1 + Real.sqrt (1 - α * κ)) * Real.sqrt (1 - α * κ) ^ n *
        Real.sqrt (∑ j, (lam 0 j - ls j) ^ 2 / w j) := by sorry

end CarbonPricingTraffic
