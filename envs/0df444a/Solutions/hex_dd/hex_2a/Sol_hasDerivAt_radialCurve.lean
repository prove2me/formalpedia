-- Prove2me | solution 1 for hasDerivAt_radialCurve
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T21:22:35.935698+00:00
-- url     : https://prove2.me/submissions/7a035b56-15f0-44e5-b651-8e0d24f072cc

module
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle
public import Definitions.hex_ba.hex_0c.Def_RequestProject_MainSpectral

set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open scoped InnerProductSpace ComplexConjugate
open MeasureTheory Set Real Metric Complex Filter Topology
theorem _root_.solution (F : ℂ → ℂ) {U : Set ℂ} (hU : IsOpen U)
    (hF : DifferentiableOn ℂ F U) {s θ : ℝ} (hs : (s : ℂ) * exp (θ * I) ∈ U) :
    HasDerivAt (fun t : ℝ => F (t * exp (θ * I))) (exp (θ * I) * deriv F (s * exp (θ * I))) s := by
  have h1 : HasDerivAt (fun t : ℝ => (t : ℂ) * exp (θ * I)) (1 * exp (θ * I)) s :=
    (hasDerivAt_id s).ofReal_comp.mul_const _
  have h2 := ((hF.differentiableAt (hU.mem_nhds hs)).hasDerivAt).comp s h1
  refine (fun {f₁ f₂ d₁ d₂ x} (ef : f₁ = f₂) (ed : d₁ = d₂) (h : HasDerivAt f₂ d₂ x) =>
    (by subst ef; subst ed; exact h : HasDerivAt f₁ d₁ x)) ?_ ?_ h2
  · funext t; rfl
  · ring
