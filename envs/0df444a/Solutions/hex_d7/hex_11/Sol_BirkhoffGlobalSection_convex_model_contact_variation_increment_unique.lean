-- Prove2me | solution 1 for BirkhoffGlobalSection.convex_model_contact_variation_increment_unique
-- status  : ACCEPTED   (prove)
-- author  : @Mazecto
-- created : 2026-10-03T22:07:32.953638+00:00
-- url     : https://prove2.me/submissions/074e0afc-20d8-45af-8eb8-7a410442da48

import Theorems.hex_b7.hex_a9.Thm_BirkhoffGlobalSection_contact_angular_lift_bundle
open BirkhoffGlobalSection Set Filter Topology
open scoped ContDiff Topology
set_option linter.unusedVariables false


set_option autoImplicit false
set_option maxHeartbeats 800000

theorem solution :
∀ {μ c : ℝ}
    (M : ConvexRegularizationModel μ c) (q : ℝ → Phase)
    (Z : ℝ → (Phase →L[ℝ] Phase)) (p : Plane) (ρ σ θ ψ : ℝ → ℝ)
    (hθ : Continuous θ) (hψ : Continuous ψ)
    (hρ : ∀ t, 0 < ρ t) (hσ : ∀ t, 0 < σ t)
    (hvθ : ∀ t, convexModelContactVariationPath M q Z t p =
      ![ρ t * Real.cos (θ t), ρ t * Real.sin (θ t)])
    (hvψ : ∀ t, convexModelContactVariationPath M q Z t p =
      ![σ t * Real.cos (ψ t), σ t * Real.sin (ψ t)]),
    ∀ t, θ t - θ 0 = ψ t - ψ 0 := by
  exact BirkhoffGlobalSection.contact_angular_lift_bundle.2.2.2.2.2.2.1
