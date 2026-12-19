-- Prove2me | Theorems.hex_30.hex_27.Thm_CarbonPricingTraffic_section_7_multi_pollutant_residual_price_error_equivalence
-- name    : CarbonPricingTraffic.section_7_multi_pollutant_residual_price_error_equivalence
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T05:16:33.769231+00:00
-- url     : https://prove2.me/theorems/30275a7c-167a-52ab-8af5-a80f361cf05b
-- title:
--   Multi-pollutant pricing: emission residual and price error are equivalent
-- statement:
--   **Multi-pollutant pricing: the emission residual is equivalent to the price error when all caps bind.**
--
--   Consider a traffic network with a $\mu$-strongly monotone latency map $\tau$ ($\mu>0$) and $J$ pollutants with constant emission factors $g_j$. Total emissions are $G_j(x)=\sum_{i,p}g_{j,p}x_{i,p}$ and caps are $B_j$. Write $C=\sum_j\|g_j\|^2$. For $\lambda\ge0$, let $x(\lambda)$ be a Wardrop equilibrium of the priced game. Let $\lambda^*$ be an equilibrium price with flow $x^*\in\mathrm{WE}(\tau+\sum_j\lambda^*_jg_j)$, satisfying complementary slackness $\lambda^*_j(B_j-G_j(x^*))=0$. Suppose every cap binds, that is, $\lambda^*_j>0$ for all $j$. Assume the emission response is $\kappa$-strongly monotone around $\lambda^*$: for all $\lambda\ge0$,
--   $$\sum_j(\lambda_j-\lambda^*_j)(G_j(x(\lambda))-G_j(x^*))\le-\kappa\|\lambda-\lambda^*\|^2 .$$
--   Then for every price vector $\lambda\ge0$,
--   $$\kappa\,\|\lambda-\lambda^*\|\ \le\ \|G(x(\lambda))-B\|\qquad\text{and}\qquad \mu\,\|G(x(\lambda))-B\|\ \le\ C\,\|\lambda-\lambda^*\| .$$
--
--   So the observable emission residual $\|G(x(\lambda))-B\|$ and the unobservable price error $\|\lambda-\lambda^*\|$ agree up to the constant factors $\kappa$ and $C/\mu$. A small residual certifies a small price error, and a small price error guarantees nearly met caps.
--
--   **Formalization Note** Norms are Euclidean, written as square roots of sums of squares. Wardrop equilibria are taken in the sense of the shared model definition `Inst.WE` with constant emission rates `Inst.constExt g`.
-- source:
--   Griesbach, Harks, Klimm, Markl, Warode, Carbon Pricing in Traffic Networks, arXiv:2508.09280v2, https://arxiv.org/abs/2508.09280, Section 7 (Conclusion), p. 40 (several pollutants; robust pricing rules); Section 5.3, pp. 33-34 (market equilibria of emission-credit markets)

import Mathlib
import Definitions.hex_0e.hex_42.Def_CarbonPricingTraffic_Model

namespace CarbonPricingTraffic

/-- Two-sided certificate: if all caps bind and the emission response is `κ`-strongly monotone, then `κ ‖λ − λ*‖ ≤ ‖G(x(λ)) − B‖` and `μ ‖G(x(λ)) − B‖ ≤ C ‖λ − λ*‖` for every `λ ≥ 0`, where `C = Σ_j Σ_ip g_j ip²`. -/
theorem section_7_multi_pollutant_residual_price_error_equivalence (N : Inst) {J : Type} [Fintype J] [DecidableEq J]
    (τ : N.Flow → N.Flow) (μ : ℝ) (hμ : 0 < μ)
    (hsm : ∀ x ∈ N.feasible, ∀ y ∈ N.feasible,
      μ * ∑ ip, (x ip - y ip) ^ 2 ≤ ∑ ip, (τ x ip - τ y ip) * (x ip - y ip))
    (g : J → N.Path → ℝ) (B : J → ℝ)
    (xs : (J → ℝ) → N.Flow) (hxs : ∀ l : J → ℝ, (∀ j, 0 ≤ l j) → xs l ∈ N.WE τ (Inst.constExt g) l)
    (ls : J → ℝ) (hpos : ∀ j, 0 < ls j) (xstar : N.Flow)
    (hxstar : xstar ∈ N.WE τ (Inst.constExt g) ls)
    (hcs : ∀ j, ls j * (B j - Inst.totalExt (Inst.constExt g) j xstar) = 0)
    (κ : ℝ)
    (hκ : ∀ l : J → ℝ, (∀ j, 0 ≤ l j) →
      ∑ j, (l j - ls j) * (Inst.totalExt (Inst.constExt g) j (xs l) -
        Inst.totalExt (Inst.constExt g) j xstar) ≤ -(κ * ∑ j, (l j - ls j) ^ 2))
    (l : J → ℝ) (hl : ∀ j, 0 ≤ l j) :
    κ * Real.sqrt (∑ j, (l j - ls j) ^ 2) ≤
        Real.sqrt (∑ j, (Inst.totalExt (Inst.constExt g) j (xs l) - B j) ^ 2) ∧
      μ * Real.sqrt (∑ j, (Inst.totalExt (Inst.constExt g) j (xs l) - B j) ^ 2) ≤
        (∑ j, ∑ ip, g j ip ^ 2) * Real.sqrt (∑ j, (l j - ls j) ^ 2) := by sorry

end CarbonPricingTraffic
