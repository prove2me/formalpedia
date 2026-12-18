-- Prove2me | Theorems.hex_40.hex_4d.Thm_AuctionsExperiments_lemma_B_1
-- name    : AuctionsExperiments.lemma_B_1
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-17T21:43:17.282686+00:00
-- url     : https://prove2.me/theorems/404d585d-eee7-57d9-bb1d-6e8e04af4c16
-- title:
--   Lemma B.1 — (H¹_θ(E*) − H²_θ(E))(θ − θ*) ≥ 0, with equality at θ*
-- statement:
--   Let $(\phi_\theta)$ be a monotone family with $H^1_\theta(E)=H^2_\theta(\phi_\theta^{-1}(E))$ for every $\theta\in\Theta$ and measurable $E\subseteq X_1$ (condition (i) of Theorem B.1), $H^2_\theta$ probability measures. For any measurable upper set $E\subseteq X_2$ and any $\theta^*\in\Theta$, writing $E^*=\uparrow\phi_{\theta^*}(E)$: $(H^1_\theta(E^*)-H^2_\theta(E))(\theta-\theta^*)\ge0$ for every $\theta\in\Theta$, and $H^1_{\theta^*}(E^*)=H^2_{\theta^*}(E)$.
--
--   Differences from the source:
--   - generalization: the lemma is stated within Theorem B.1’s setting (compact Θ, densities, affiliation of H², condition (i)) → only the monotone family, condition (i) and H²_θ probability measures are assumed; reason: the proof uses nothing else; the source statement is the special case
--   - encoding: any upper set E ⊆ X₂ → any measurable upper set E; reason: H²_θ(E) and condition 3 of the monotone family concern measurable sets
-- source:
--   arXiv:2609.21168v1, Online Appendix, Lemma B.1, p. 4 (PDF 49)

import Mathlib
import Definitions.hex_69.hex_dc.Def_AuctionsExperiments_Lehmann

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace AuctionsExperiments

/-- Lemma B.1 (arXiv:2609.21168v1, Online Appendix p. 4 = PDF 49). Let `(ϕ_θ)` be a monotone
family with `H₁_θ(E) = H₂_θ(ϕ_θ⁻¹(E))` for `θ ∈ Θ` and measurable `E ⊆ X₁` (condition (i) of
Theorem B.1). For any measurable upper set `E ⊆ X₂` and any `θ* ∈ Θ`, with `E* = ↑ϕ_θ*(E)`:
`(H₁_θ(E*) − H₂_θ(E))(θ − θ*) ≥ 0` for every `θ ∈ Θ`, and `H₁_θ*(E*) = H₂_θ*(E)`. -/
theorem lemma_B_1 {X₁ X₂ : Type*} [Lattice X₁] [Lattice X₂] [MeasurableSpace X₁]
    [MeasurableSpace X₂] (Θ : Set ℝ) (H₁ : ℝ → Measure X₁) (H₂ : ℝ → Measure X₂)
    (hprob₂ : ∀ θ ∈ Θ, IsProbabilityMeasure (H₂ θ)) (φ : ℝ → X₂ → X₁)
    (hφ : IsMonotoneFamily Θ H₂ φ)
    (hrel : ∀ θ ∈ Θ, ∀ E : Set X₁, MeasurableSet E → H₁ θ E = H₂ θ (φ θ ⁻¹' E))
    (E : Set X₂) (hE : IsUpperSet E) (hEm : MeasurableSet E) (θs : ℝ) (hθs : θs ∈ Θ) :
    (∀ θ ∈ Θ, 0 ≤ ((H₁ θ (upperClosure (φ θs '' E) : Set X₁)).toReal - (H₂ θ E).toReal) *
      (θ - θs)) ∧
    H₁ θs (upperClosure (φ θs '' E) : Set X₁) = H₂ θs E := by sorry

end AuctionsExperiments
