-- Prove2me | Theorems.hex_16.hex_b8.Thm_CarbonPricingTraffic_section_7_multi_pollutant_separate_steps_residual_price_error_equivalence
-- name    : CarbonPricingTraffic.section_7_multi_pollutant_separate_steps_residual_price_error_equivalence
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T10:30:00.138636+00:00
-- url     : https://prove2.me/theorems/16b8a4a1-3770-551f-81ae-87f23e9f1dc2
-- title:
--   Multi-pollutant pricing in weighted norms: emission residual and price error are equivalent
-- statement:
--   **Multi-pollutant pricing in weighted norms: the emission residual is equivalent to the price error when all caps bind.**
--
--   Consider a traffic network with a $\mu$-strongly monotone latency map $\tau$ ($\mu>0$) and $J$ pollutants with constant emission factors $g_j$. Total emissions are $G_j(x)=\sum_{i,p}g_{j,p}x_{i,p}$ and caps are $B_j$. Write $C_w=\sum_jw_j\|g_j\|^2$, and for step weights $w_j>0$ use the dual pair of weighted norms $\|v\|_w=\bigl(\sum_jv_j^2/w_j\bigr)^{1/2}$ on prices and $\|u\|_{w^{-1}}=\bigl(\sum_jw_ju_j^2\bigr)^{1/2}$ on emissions. For $\lambda\ge0$, let $x(\lambda)$ be a Wardrop equilibrium of the priced game. Let $\lambda^*$ be an equilibrium price with flow $x^*\in\mathrm{WE}(\tau+\sum_j\lambda^*_jg_j)$, satisfying complementary slackness $\lambda^*_j(B_j-G_j(x^*))=0$. Suppose every cap binds, that is, $\lambda^*_j>0$ for all $j$. Assume the emission response is $\kappa$-strongly monotone around $\lambda^*$: for all $\lambda\ge0$,
--   $$\sum_j(\lambda_j-\lambda^*_j)(G_j(x(\lambda))-G_j(x^*))\le-\kappa\|\lambda-\lambda^*\|_w^2 .$$
--   Then for every price vector $\lambda\ge0$,
--   $$\kappa\,\|\lambda-\lambda^*\|_w\ \le\ \|G(x(\lambda))-B\|_{w^{-1}}\qquad\text{and}\qquad \mu\,\|G(x(\lambda))-B\|_{w^{-1}}\ \le\ C_w\,\|\lambda-\lambda^*\|_w .$$
--
--   So the observable emission residual $\|G(x(\lambda))-B\|$ and the unobservable price error $\|\lambda-\lambda^*\|$ agree up to the constant factors $\kappa$ and $C_w/\mu$, when both are measured in the weighted norms natural for pricing with steps $\alpha w_j$. With $w\equiv1$ this is the unweighted equivalence. A small residual certifies a small price error, and a small price error guarantees nearly met caps.
--
--   **Formalization Note** Weighted norms are written as square roots of weighted sums of squares. Wardrop equilibria are taken in the sense of the shared model definition `Inst.WE` with constant emission rates `Inst.constExt g`.
-- source:
--   Griesbach, Harks, Klimm, Markl, Warode, Carbon Pricing in Traffic Networks, arXiv:2508.09280v2, https://arxiv.org/abs/2508.09280, Section 7 (Conclusion), p. 40 (several pollutants; robust pricing rules); Section 5.3, pp. 33-34 (market equilibria of emission-credit markets)

import Mathlib
import Definitions.hex_0e.hex_42.Def_CarbonPricingTraffic_Model

namespace CarbonPricingTraffic

/-- Weighted two-sided certificate: if all caps bind and the emission response is `κ`-strongly monotone in `‖v‖_w² = ∑_j v_j² / w_j`, then `κ ‖λ − λ*‖_w ≤ ‖G(x(λ)) − B‖_{w⁻¹}` and `μ ‖G(x(λ)) − B‖_{w⁻¹} ≤ C_w ‖λ − λ*‖_w` for every `λ ≥ 0`, where `‖u‖_{w⁻¹}² = ∑_j w_j u_j²` and `C_w = ∑_j w_j ‖g_j‖²` (Griesbach et al., arXiv:2508.09280v2: Lemma 4.1, p. 25; Section 5.3, pp. 33–34; Section 7, p. 40). -/
theorem section_7_multi_pollutant_separate_steps_residual_price_error_equivalence (N : Inst) {J : Type} [Fintype J] [DecidableEq J]
    (τ : N.Flow → N.Flow) (μ : ℝ) (hμ : 0 < μ)
    (hsm : ∀ x ∈ N.feasible, ∀ y ∈ N.feasible,
      μ * ∑ ip, (x ip - y ip) ^ 2 ≤ ∑ ip, (τ x ip - τ y ip) * (x ip - y ip))
    (g : J → N.Path → ℝ) (B : J → ℝ) (w : J → ℝ) (hw : ∀ j, 0 < w j)
    (xs : (J → ℝ) → N.Flow) (hxs : ∀ l : J → ℝ, (∀ j, 0 ≤ l j) → xs l ∈ N.WE τ (Inst.constExt g) l)
    (ls : J → ℝ) (hpos : ∀ j, 0 < ls j) (xstar : N.Flow)
    (hxstar : xstar ∈ N.WE τ (Inst.constExt g) ls)
    (hcs : ∀ j, ls j * (B j - Inst.totalExt (Inst.constExt g) j xstar) = 0)
    (κ : ℝ)
    (hκ : ∀ l : J → ℝ, (∀ j, 0 ≤ l j) →
      ∑ j, (l j - ls j) * (Inst.totalExt (Inst.constExt g) j (xs l) -
        Inst.totalExt (Inst.constExt g) j xstar) ≤ -(κ * ∑ j, (l j - ls j) ^ 2 / w j))
    (l : J → ℝ) (hl : ∀ j, 0 ≤ l j) :
    κ * Real.sqrt (∑ j, (l j - ls j) ^ 2 / w j) ≤
        Real.sqrt (∑ j, w j * (Inst.totalExt (Inst.constExt g) j (xs l) - B j) ^ 2) ∧
      μ * Real.sqrt (∑ j, w j * (Inst.totalExt (Inst.constExt g) j (xs l) - B j) ^ 2) ≤
        (∑ j, w j * ∑ ip, g j ip ^ 2) * Real.sqrt (∑ j, (l j - ls j) ^ 2 / w j) := by sorry

end CarbonPricingTraffic
