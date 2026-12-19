-- Prove2me | Theorems.hex_28.hex_83.Thm_CarbonPricingTraffic_section_7_affine_emission_change_identity
-- name    : CarbonPricingTraffic.section_7_affine_emission_change_identity
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T20:17:56.918859+00:00
-- url     : https://prove2.me/theorems/28839f14-4789-58d4-838a-1db640eb9912
-- title:
--   Affine travel times on a common support: $(\lambda_2-\lambda_1)(G(x^2)-G(x^1)) = -\langle \Delta, A\Delta\rangle$
-- statement:
--   Lemma 4.1 of the source (p. 25) shows that total emissions do not increase with the carbon price. On a price interval where the tight support stays fixed (the setting of Lemma 5.3 and Lemma 5.4, pp. 29–30), affine travel times give an *exact* formula for the emission change. This result states that formula for general, possibly non-separable, affine travel times, in line with Section 7.
--
--   **Setting.** The travel times are
--
--   $$
--   \tau_p(x) = \sum_q A_{p,q}\, x_q + b_p ,
--   $$
--
--   for an arbitrary real matrix $A$. There is one pollutant with constant factors $g_p$, and the total emission of a flow $x$ is $G(x) = \sum_p g_p x_p$. Let $x^1 \in \mathrm{WE}(\lambda_1)$ and $x^2 \in \mathrm{WE}(\lambda_2)$ have the same tight support: a path is cheapest for its commodity at $(\lambda_1, x^1)$ if and only if it is cheapest at $(\lambda_2, x^2)$.
--
--   **Claim.** With $\Delta = x^2 - x^1$,
--
--   $$
--   (\lambda_2 - \lambda_1)\,\bigl(G(x^2) - G(x^1)\bigr) \;=\; -\,\langle \Delta, A\Delta\rangle .
--   $$
--
--   Two consequences follow:
--
--   - If $A$ is monotone, the emission change always has the opposite sign of the price change.
--   - If $A$ is strictly monotone, the emission change is strictly negative for $\lambda_1 < \lambda_2$ unless the equilibrium does not move. On a support piece of length $\kappa = \lambda_2 - \lambda_1$, the emission reduction equals the "congestion energy" $\langle\Delta, A\Delta\rangle$ of the flow shift divided by $\kappa$.
--
--   The identity explains, piece by piece, why emissions fall with the price, and it gives the slope of the piecewise-affine price–emission curve once the direction of the equilibrium is known.
-- source:
--   Griesbach, Harks, Klimm, Markl, Warode, Carbon Pricing in Traffic Networks, arXiv:2508.09280v2, Lemma 4.1 (p. 25); active supports (12)-(13) and Lemma 5.3 (p. 29); Lemma 5.4 and (14) (p. 30); Section 7 (p. 40), extension beyond separable piecewise-affine travel times

import Mathlib
import Definitions.hex_0e.hex_42.Def_CarbonPricingTraffic_Model

namespace CarbonPricingTraffic

/-- **Affine travel times: exact emission change between two equilibria with a common tight
support** (Griesbach, Harks, Klimm, Markl and Warode, Carbon Pricing in Traffic Networks,
arXiv:2508.09280v2, Lemma 4.1, p. 25: total externality is nonincreasing in the price; active
supports (12)–(13) and Lemma 5.3, p. 29; Lemma 5.4 and (14), p. 30; Section 7, p. 40, extending the
algorithms beyond separable piecewise-affine travel times). Let `τ_p(x) = ∑_q A_{p,q} x_q + b_p`
with an arbitrary matrix `A`, constant externality factors `g`, `G(x) = ∑_p g_p x_p`, and let
`x¹ ∈ WE(λ₁)`, `x² ∈ WE(λ₂)` have the same tight support (a path is cheapest for its commodity at
`(λ₁, x¹)` iff it is at `(λ₂, x²)`). Then, with `Δ = x² − x¹`,
`(λ₂ − λ₁) (G(x²) − G(x¹)) = −⟨Δ, A Δ⟩`.
In particular, if `A` is monotone the emission change has the opposite sign of the price change,
and if `A` is strictly monotone it is strictly negative for `λ₁ < λ₂` unless `x¹ = x²`. -/
theorem section_7_affine_emission_change_identity (N : Inst) (A : N.Path → N.Path → ℝ)
    (b : N.Path → ℝ) (g0 : N.Path → ℝ) (x₁ x₂ : N.Flow) (l₁ l₂ : ℝ) :
    let τ : N.Flow → N.Flow := fun x p => ∑ q, A p q * x q + b p
    let c : ℝ → N.Flow → N.Flow := fun l => Inst.pricedCost τ (N.single g0) (fun _ => l)
    x₁ ∈ N.WE1 τ g0 l₁ → x₂ ∈ N.WE1 τ g0 l₂ →
    (∀ ip : N.Path, (∀ q : N.P ip.1, c l₁ x₁ ip ≤ c l₁ x₁ ⟨ip.1, q⟩) ↔
      (∀ q : N.P ip.1, c l₂ x₂ ip ≤ c l₂ x₂ ⟨ip.1, q⟩)) →
    (l₂ - l₁) * (N.G1 g0 x₂ - N.G1 g0 x₁) =
      -∑ p, (x₂ p - x₁ p) * ∑ q, A p q * (x₂ q - x₁ q) := by sorry

end CarbonPricingTraffic
