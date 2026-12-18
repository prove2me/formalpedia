-- Prove2me | Theorems.hex_1d.hex_3c.Thm_AuctionsExperiments_theorem_B_1
-- name    : AuctionsExperiments.theorem_B_1
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-17T21:44:13.8378+00:00
-- url     : https://prove2.me/theorems/1d3c6760-9917-5d17-b5d5-7f5bf8f53552
-- title:
--   Theorem B.1 — Lehmann’s comparison for multi-dimensional signals on lattices via monotone families
-- statement:
--   Let $\Theta\subseteq\mathbb R$ be compact with a prior $q_0$ on $\Theta$, and let $H^1=(H^1_\theta)$, $H^2=(H^2_\theta)$ be experiments (measurable in $\theta$) on measurable lattices $X_1$, $X_2$, where $H^2_\theta$ has density $h^2_\theta$ with respect to a σ-finite measure on $X_2$ (jointly measurable in $(\theta,x)$). Suppose (i) there is a monotone family $(\phi_\theta)$ with $H^1_\theta(E)=H^2_\theta(\phi_\theta^{-1}(E))$ for each $\theta\in\Theta$ and measurable $E\subseteq X_1$, and (ii) $H^2$ satisfies affiliation: $h^2(x\wedge x'\mid\theta')h^2(x\vee x'\mid\theta)\ge h^2(x\mid\theta)h^2(x'\mid\theta')$ for all $x,x'$ and $\theta>\theta'$. Then $U(D,H^1)\ge U(D,H^2)$ for every monotone decision problem $D$.
--
--   Differences from the source:
--   - generalization: each H^i_θ admits a density with respect to some underlying measure on X_i (i = 1, 2) → a density is assumed only for H²; reason: the density of H¹ is never used; the source statement is the special case
--   - reading: “some underlying measure on X₂” → a σ-finite measure ν₂; reason: densities are taken with respect to σ-finite measures (Radon–Nikodym)
--   - encoding: experiments H^i = (H^i_θ) and the expectation over θ ∼ q0 → θ ↦ H^i_θ measurable, (θ, x) ↦ h²_θ(x) jointly measurable; reason: the joint law of (θ, signal), hence U, is only defined for measurable families
--   - encoding: U(D, G) = max over σ : ℝ^n_+ → A → supremum over measurable σ : ℝ^n → ℝ with values in A; reason: attainment is not part of the claim; measurability makes the expectation defined
--   - reading: u single-peaked in a with maximizer a*(θ) increasing in θ; A finite or a compact interval → MonotoneDP: strictly increasing on A ∩ (−∞, a*(θ)] and strictly decreasing on A ∩ [a*(θ), ∞), a* monotone on Θ; A finite nonempty or [a₀, a₁]; reason: the standard meaning of single-peaked with a unique peak a*(θ) = argmax
-- source:
--   arXiv:2609.21168v1, Online Appendix, Theorem B.1, p. 1 (PDF 46)

import Mathlib
import Definitions.hex_e6.hex_68.Def_AuctionsExperiments_Payoff
import Definitions.hex_69.hex_dc.Def_AuctionsExperiments_Lehmann

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace AuctionsExperiments

/-- Theorem B.1 (arXiv:2609.21168v1, Online Appendix p. 1 = PDF 46). `Θ ⊆ ℝ` compact, prior `q0`
on `Θ`; experiments `H₁_θ ∈ Δ(X₁)`, `H₂_θ ∈ Δ(X₂)` on measurable lattices, `H₂_θ` with density
`h₂ θ` with respect to a σ-finite measure `ν₂`. If (i) `H₁_θ(E) = H₂_θ(ϕ_θ⁻¹(E))` for each
`θ ∈ Θ` and measurable `E ⊆ X₁`, for a monotone family `(ϕ_θ)`, and (ii) `H₂` satisfies
affiliation, then `U(D, H₁) ≥ U(D, H₂)` for every monotone decision problem `D`. -/
theorem theorem_B_1 {X₁ X₂ : Type*} [Lattice X₁] [Lattice X₂] [MeasurableSpace X₁]
    [MeasurableSpace X₂] (Θ : Set ℝ) (hΘ : IsCompact Θ) (q0 : Measure ℝ) [IsProbabilityMeasure q0]
    (hq0 : q0 Θᶜ = 0) (H₁ : ℝ → Measure X₁) (H₂ : ℝ → Measure X₂)
    (hH₁ : Measurable H₁) (hH₂ : Measurable H₂)
    (hprob₁ : ∀ θ ∈ Θ, IsProbabilityMeasure (H₁ θ)) (hprob₂ : ∀ θ ∈ Θ, IsProbabilityMeasure (H₂ θ))
    (ν₂ : Measure X₂) [SigmaFinite ν₂] (h₂ : ℝ → X₂ → ℝ≥0∞)
    (hh₂ : Measurable (fun z : ℝ × X₂ => h₂ z.1 z.2))
    (hdens : ∀ θ ∈ Θ, H₂ θ = ν₂.withDensity (h₂ θ))
    (φ : ℝ → X₂ → X₁) (hφ : IsMonotoneFamily Θ H₂ φ)
    (hrel : ∀ θ ∈ Θ, ∀ E : Set X₁, MeasurableSet E → H₁ θ E = H₂ θ (φ θ ⁻¹' E))
    (haff : IsAffiliatedFamily Θ h₂) (D : MonotoneDP Θ) :
    valueOfInfo D q0 H₂ ≤ valueOfInfo D q0 H₁ := by sorry

end AuctionsExperiments
