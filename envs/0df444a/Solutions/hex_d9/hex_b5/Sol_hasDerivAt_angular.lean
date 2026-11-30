-- Prove2me | solution 1 for hasDerivAt_angular
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T20:23:51.309617+00:00
-- url     : https://prove2.me/submissions/8d89ecbb-1566-4886-909b-d899dbbf036e

module
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle

set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open Complex
theorem _root_.solution {F : ℂ → ℂ} {r θ : ℝ}
    (hF : DifferentiableAt ℂ F (r * exp (θ * I))) :
    HasDerivAt (fun t : ℝ => F (r * exp (t * I)))
      (I * r * exp (θ * I) * deriv F (r * exp (θ * I))) θ := by
  have h1 : HasDerivAt (fun t : ℝ => (r : ℂ) * exp (t * I)) (r * (exp (θ * I) * I)) θ := by
    have h2 : HasDerivAt (fun t : ℝ => (t : ℂ) * I) I θ := by
      simpa using (Complex.ofRealCLM.hasDerivAt (x := θ)).mul_const I
    exact (h2.cexp).const_mul (r : ℂ)
  have hcomp := hF.hasDerivAt.comp θ h1
  refine (fun {f₁ f₂ d₁ d₂ x} (ef : f₁ = f₂) (ed : d₁ = d₂) (h : HasDerivAt f₂ d₂ x) =>
    (by subst ef; subst ed; exact h : HasDerivAt f₁ d₁ x)) ?_ ?_ hcomp
  · funext t
    simp only [Function.comp_apply]
  · ring
