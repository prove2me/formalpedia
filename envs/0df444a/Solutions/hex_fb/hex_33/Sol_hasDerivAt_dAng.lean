-- Prove2me | solution 1 for hasDerivAt_dAng
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T20:24:41.791397+00:00
-- url     : https://prove2.me/submissions/76b4c413-5c8e-4366-b014-7be5fcef780d

module
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle
public import Theorems.hex_27.hex_56.Thm_circ_mem_ball


set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open scoped InnerProductSpace
open MeasureTheory Set Real Metric Complex Filter Topology Asymptotics
variable {G : ℂ → ℂ} (k : ℝ)
theorem _root_.solution (hG : DifferentiableOn ℂ G (ball 0 1)) {r : ℝ} (hr : r ∈ Ico (0 : ℝ) 1)
    (θ : ℝ) : HasDerivAt (fun s => dAng G s θ) (dMix G r θ) r := by
  have hmem := circ_mem_ball hr θ
  have hd : DifferentiableAt ℂ (deriv G) (r * exp (θ * I)) :=
    ((hG.deriv isOpen_ball) _ hmem).differentiableAt (isOpen_ball.mem_nhds hmem)
  have h1 : HasDerivAt (fun s : ℝ => (s : ℂ) * exp (θ * I)) (exp (θ * I)) r := by
    simpa using (Complex.ofRealCLM.hasDerivAt (x := r)).mul_const (exp (θ * I))
  have h2 := hd.hasDerivAt.comp r h1
  have h3 : HasDerivAt (fun s : ℝ => I * (s : ℂ) * exp (θ * I)) (I * exp (θ * I)) r := by
    simpa [mul_assoc] using h1.const_mul I
  have h := h3.mul h2
  unfold dAng dMix
  refine (fun {f₁ f₂ d₁ d₂ x} (ef : f₁ = f₂) (ed : d₁ = d₂) (h : HasDerivAt f₂ d₂ x) =>
    (by subst ef; subst ed; exact h : HasDerivAt f₁ d₁ x)) ?_ ?_ h
  · funext s
    rfl
  · simp only [Function.comp_apply]
    ring
