-- Prove2me | Theorems.hex_0d.hex_66.Thm_CarbonPricingTraffic_section_7_multi_pollutant_trial_and_error_noisy_separate_steps_cap_violation_bound
-- name    : CarbonPricingTraffic.section_7_multi_pollutant_trial_and_error_noisy_separate_steps_cap_violation_bound
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T10:06:37.781489+00:00
-- url     : https://prove2.me/theorems/0d66cfbb-cca5-5bf9-9bf8-8e83ada58c92
-- title:
--   Noisy weighted multi-pollutant pricing: geometric bound on emission-cap violations
-- statement:
--   **Noisy multi-pollutant pricing with a separate step weight for each credit market: geometric bound on emission-cap violations.**
--
--   Consider a traffic network with a $\mu$-strongly monotone latency map $\tau$ ($\mu>0$) and $J$ pollutants with constant emission factors $g_j$. Total emissions are $G_j(x)=\sum_{i,p}g_{j,p}x_{i,p}$ and caps are $B_j$. For $\lambda\ge0$, let $x(\lambda)$ be a Wardrop equilibrium of the priced game. Let $\lambda^*\ge0$ be an equilibrium price with flow $x^*$, so that $G_j(x^*)\le B_j$ and $\lambda^*_j(B_j-G_j(x^*))=0$. Each pollutant has a step weight $w_j>0$. Write $C_w=\sum_jw_j\|g_j\|^2$ and $\|v\|_w=\bigl(\sum_jv_j^2/w_j\bigr)^{1/2}$.
--
--   Starting from $\lambda^0\ge0$, the regulator observes noisy emissions $o^k$ and updates
--   $$\lambda^{k+1}_j=\max\{0,\ \lambda^k_j+\alpha w_j(o^k_j-B_j)\},\qquad\alpha>0 .$$
--   Assume:
--
--   1. the emission response is $\kappa$-strongly monotone around $\lambda^*$ in the weighted norm, with $\kappa>0$;
--   2. $\alpha\kappa\le1$ and $\alpha C_w^2\le\kappa\mu^2$;
--   3. the weighted observation errors are bounded: $\bigl(\sum_jw_j(o^k_j-G_j(x(\lambda^k)))^2\bigr)^{1/2}\le V$ for all $k$.
--
--   Then, with $q=\sqrt{1-\alpha\kappa}\in[0,1)$, for every round $n$ and every pollutant $j$,
--   $$\mu\,\bigl(G_j(x(\lambda^n))-B_j\bigr)\le\|g_j\|\sqrt{C_w}\,\Bigl(q^n\|\lambda^0-\lambda^*\|_w+\frac{\alpha V}{1-q}\Bigr).$$
--
--   The emission caps may be exceeded along the price path, but the excess decays geometrically, up to a residual proportional to the weighted observation noise $V$. With $w\equiv1$ this is the cap-violation bound for the unweighted noisy update.
--
--   **Formalization Note** Assumption 1 is stated as $\sum_j(\lambda_j-\lambda^*_j)(G_j(x(\lambda))-G_j(x^*))\le-\kappa\|\lambda-\lambda^*\|_w^2$ for all $\lambda\ge0$. Wardrop equilibria are taken in the sense of the shared model definition `Inst.WE` with constant emission rates `Inst.constExt g`. Weighted norms are written as `Real.sqrt` of weighted sums of squares.
-- source:
--   Griesbach, Harks, Klimm, Markl, Warode, Carbon Pricing in Traffic Networks, arXiv:2508.09280v2, https://arxiv.org/abs/2508.09280, Section 7 (Conclusion), p. 40 (several pollutants; robust pricing rules); Section 5.3, pp. 33-34 (market equilibria of emission-credit markets)

import Mathlib
import Definitions.hex_0e.hex_42.Def_CarbonPricingTraffic_Model

namespace CarbonPricingTraffic

/-- Emission-cap violation bound for noisy weighted multi-pollutant pricing: under the hypotheses of the weighted noisy linear rate with `κ > 0` (step `α w_j`, weighted errors `√(Σ_j w_j (obs_kj − G_j)²) ≤ V`), `μ (G_j(x(λ_n)) − B_j) ≤ ‖g_j‖ √C_w (q^n ‖λ_0 − λ*‖_w + α V / (1 − q))` with `q = √(1 − α κ)` and `C_w = Σ_j w_j ‖g_j‖²` (Griesbach et al., arXiv:2508.09280v2: Lemma 4.1, p. 25; Section 7, p. 40). -/
theorem section_7_multi_pollutant_trial_and_error_noisy_separate_steps_cap_violation_bound (N : Inst) {J : Type} [Fintype J] [DecidableEq J]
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
    (lam : ℕ → J → ℝ) (h0 : ∀ j, 0 ≤ lam 0 j) (obs : ℕ → J → ℝ)
    (hstep : ∀ k j, lam (k + 1) j = max 0 (lam k j + α * w j * (obs k j - B j)))
    (V : ℝ) (hV : ∀ k,
      Real.sqrt (∑ j, w j * (obs k j - Inst.totalExt (Inst.constExt g) j (xs (lam k))) ^ 2) ≤ V) :
    ∀ n j, μ * (Inst.totalExt (Inst.constExt g) j (xs (lam n)) - B j) ≤
      Real.sqrt (∑ ip, g j ip ^ 2) * Real.sqrt (∑ j, w j * ∑ ip, g j ip ^ 2) *
        (Real.sqrt (1 - α * κ) ^ n * Real.sqrt (∑ j, (lam 0 j - ls j) ^ 2 / w j) +
          α * V / (1 - Real.sqrt (1 - α * κ))) := by sorry

end CarbonPricingTraffic
