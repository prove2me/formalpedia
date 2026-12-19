-- Prove2me | Theorems.hex_37.hex_65.Thm_CarbonPricingTraffic_lemma_4_1_emission_cocoercive
-- name    : CarbonPricingTraffic.lemma_4_1_emission_cocoercive
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T06:25:41.125841+00:00
-- url     : https://prove2.me/theorems/37654162-8a8c-5ad0-aa4c-2cc23e4a06c2
-- title:
--   The emission response to prices is co-coercive
-- statement:
--   **The emission response to prices is co-coercive.**
--
--   Let $\tau$ be a travel-time map that is $\mu$-strongly monotone on the set of feasible flows, with $\mu>0$:
--   $$\mu\|x-y\|^2\le\langle\tau(x)-\tau(y),x-y\rangle .$$
--   There are externality classes $j\in J$ with constant externality factors $g_j\in\mathbb R^{P}$ and total externalities $G_j(x)=\sum_pg_{j,p}x_p$. Write
--   $$C=\sum_j\|g_j\|^2 .$$
--   Let $\lambda^1,\lambda^2\in\mathbb R^J$ be price vectors, and let $x^1\in\mathrm{WE}(\lambda^1)$ and $x^2\in\mathrm{WE}(\lambda^2)$ be Wardrop equilibria for the priced costs $\tau+\sum_j\lambda^1_jg_j$ and $\tau+\sum_j\lambda^2_jg_j$. Then
--   $$\mu\,\bigl\|G(x^2)-G(x^1)\bigr\|^2\ \le\ C\cdot\Bigl(-\sum_j(\lambda^2_j-\lambda^1_j)\bigl(G_j(x^2)-G_j(x^1)\bigr)\Bigr).$$
--
--   In words: the map $\lambda\mapsto-G(x(\lambda))$ is $\mu/C$-co-coercive, that is, inverse strongly monotone. This is a quantitative multi-class strengthening of the monotonicity in Lemma 4.1, which says that a higher price never increases the externality. Co-coercivity is the property behind convergence of projected price-update (trial-and-error) schemes with step sizes up to $2\mu/C$, without any strong monotonicity in prices.
--
--   **Formalization Note** Norms are Euclidean. Wardrop equilibria are taken in the sense of `Inst.WE` with constant externality rates `Inst.constExt g`; no sign restriction on the prices is needed.
-- source:
--   Griesbach, Harks, Klimm, Markl, Warode, Carbon Pricing in Traffic Networks, arXiv:2508.09280v2, https://arxiv.org/abs/2508.09280, Lemma 4.1 and its proof, p. 25, and Remark 4.1 (several externality classes), p. 25; co-coercive quantitative version for strongly monotone travel times

import Mathlib
import Definitions.hex_0e.hex_42.Def_CarbonPricingTraffic_Model

namespace CarbonPricingTraffic

/-- Co-coercivity of the emission response (quantitative Lemma 4.1, several classes): for a `μ`-strongly monotone travel-time map, constant externality factors `g_j` and `C = ∑_j ‖g_j‖²`, any equilibria `x₁ ∈ WE(λ₁)`, `x₂ ∈ WE(λ₂)` satisfy `μ ‖G(x₂) − G(x₁)‖² ≤ C · (−⟨λ₂ − λ₁, G(x₂) − G(x₁)⟩)`. -/
theorem lemma_4_1_emission_cocoercive (N : Inst) {J : Type} [Fintype J] [DecidableEq J]
    (τ : N.Flow → N.Flow) (μ : ℝ) (hμ : 0 < μ)
    (hsm : ∀ x ∈ N.feasible, ∀ y ∈ N.feasible,
      μ * ∑ ip, (x ip - y ip) ^ 2 ≤ ∑ ip, (τ x ip - τ y ip) * (x ip - y ip))
    (g : J → N.Path → ℝ) (l₁ l₂ : J → ℝ) (x₁ x₂ : N.Flow)
    (hx₁ : x₁ ∈ N.WE τ (Inst.constExt g) l₁) (hx₂ : x₂ ∈ N.WE τ (Inst.constExt g) l₂) :
    μ * ∑ j, (Inst.totalExt (Inst.constExt g) j x₂ - Inst.totalExt (Inst.constExt g) j x₁) ^ 2 ≤
      (∑ j, ∑ ip, g j ip ^ 2) *
        -∑ j, (l₂ j - l₁ j) * (Inst.totalExt (Inst.constExt g) j x₂ -
          Inst.totalExt (Inst.constExt g) j x₁) := by sorry

end CarbonPricingTraffic
