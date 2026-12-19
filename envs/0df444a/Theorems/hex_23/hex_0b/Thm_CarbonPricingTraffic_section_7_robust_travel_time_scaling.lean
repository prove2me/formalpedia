-- Prove2me | Theorems.hex_23.hex_0b.Thm_CarbonPricingTraffic_section_7_robust_travel_time_scaling
-- name    : CarbonPricingTraffic.section_7_robust_travel_time_scaling
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T19:17:12.035237+00:00
-- url     : https://prove2.me/theorems/230b8a4a-4139-54e2-a8eb-d0ba802a4733
-- title:
--   Robust carbon price under uncertain travel-time scale
-- statement:
--   Section 7 of the paper calls for "pricing rules that are robust to equilibrium selection and to uncertain travel-time and emission parameters". This theorem gives such a rule when the travel-time costs are known only up to a common scale. That happens, for example, when the value of time used to convert minutes into monetary units is uncertain, or when congestion levels are uniformly misestimated.
--
--   Consider a non-atomic routing game with nominal path travel times $\tau$ that are monotone on feasible flows, and constant emission factors $g^0_p$. The true travel times are $\theta\tau$ for an unknown scale $\theta\in[\theta_1,\theta_2]$ with $\theta_1>0$. For travel times $\sigma$ and price $\lambda$, write $\mathrm{WE}_\sigma(\lambda)$ for the Wardrop equilibria with respect to $\sigma_p+\lambda g^0_p$, and $G(x)=\sum_p g^0_p x_p$ for the total emission.
--
--   1. **Scaling.** For every $\theta>0$ and every $\lambda$,
--
--   $$
--   \mathrm{WE}_{\theta\tau}(\lambda)=\mathrm{WE}_{\tau}(\lambda/\theta).
--   $$
--
--   2. **Robust certificate.** Let $\lambda\ge0$ and $B\in\mathbb R$. Suppose $\mathrm{WE}_\tau(\lambda/\theta_2)$ is nonempty and every flow $y$ in it satisfies $G(y)\le B$. Then, for every $\theta\in[\theta_1,\theta_2]$, every equilibrium $x\in\mathrm{WE}_{\theta\tau}(\lambda)$ of the true game satisfies $G(x)\le B$.
--
--   The worst case is the largest travel-time scale $\theta_2$, where the carbon price is weakest relative to travel time. Checking the nominal game once, at the deflated price $\lambda/\theta_2$, certifies the budget for every scale and every equilibrium selection.
--
--
--   **Citation note.** The page reference in the Lean docstring is off; the correct reference is Lemma 4.1 (p. 25) of arXiv:2508.09280v2.
-- source:
--   Griesbach, Harks, Klimm, Markl, Warode, Carbon Pricing in Traffic Networks, arXiv:2508.09280v2, Section 7 (Conclusion), p. 40: pricing rules robust to equilibrium selection and uncertain travel-time parameters; Lemma 4.1 (p. 25)

import Mathlib
import Definitions.hex_0e.hex_42.Def_CarbonPricingTraffic_Model

namespace CarbonPricingTraffic

/-- **A robust carbon price under uncertain travel-time scale** (Griesbach, Harks, Klimm, Markl
and Warode, Carbon Pricing in Traffic Networks, arXiv:2508.09280v2, Section 7, p. 40: "pricing
rules that are robust to equilibrium selection and to uncertain travel-time and emission
parameters"; Lemma 4.1, p. 16). Let the nominal travel times `τ` be monotone, the emission factors
`g0` constant, and the true travel times be `θ τ` for an unknown value-of-time / congestion scale
`θ ∈ [θ₁, θ₂]`, `θ₁ > 0`. Then
1. a carbon price `λ` in the true game acts as the price `λ / θ` in the nominal game:
   `WE_{θτ}(λ) = WE_τ(λ / θ)` for every `θ > 0`;
2. (robust certificate) if `λ ≥ 0`, `WE_τ(λ / θ₂)` is nonempty and every flow in it has
   `G ≤ B`, then for every `θ ∈ [θ₁, θ₂]` every equilibrium of the true game at price `λ` has
   `G ≤ B`, whichever equilibrium is selected. -/
theorem section_7_robust_travel_time_scaling (N : Inst) (τ : N.Flow → N.Flow)
    (hmon : ∀ x ∈ N.feasible, ∀ y ∈ N.feasible, 0 ≤ ∑ ip, (τ x ip - τ y ip) * (x ip - y ip))
    (g0 : N.Path → ℝ) :
    (∀ θ lam : ℝ, 0 < θ → N.WE1 (fun x ip => θ * τ x ip) g0 lam = N.WE1 τ g0 (lam / θ)) ∧
    (∀ θ₁ θ₂ lam B : ℝ, 0 < θ₁ → 0 ≤ lam → (N.WE1 τ g0 (lam / θ₂)).Nonempty →
      (∀ y ∈ N.WE1 τ g0 (lam / θ₂), N.G1 g0 y ≤ B) →
      ∀ θ ∈ Set.Icc θ₁ θ₂, ∀ x ∈ N.WE1 (fun x ip => θ * τ x ip) g0 lam, N.G1 g0 x ≤ B) := by sorry

end CarbonPricingTraffic
