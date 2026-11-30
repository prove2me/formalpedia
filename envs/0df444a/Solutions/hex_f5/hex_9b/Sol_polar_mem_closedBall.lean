-- Prove2me | solution 1 for polar_mem_closedBall
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T18:31:25.492863+00:00
-- url     : https://prove2.me/submissions/b6aa1d61-75d5-477e-a713-8884820bfc9f

module
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle

set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open scoped InnerProductSpace ComplexConjugate
open MeasureTheory Set Real Metric Complex Filter Topology
variable {k R : ℝ} {ψ : ℂ → ℂ}
theorem _root_.solution {R2 ρ : ℝ} (hρ : ρ ∈ Ioc 0 R2) (θ : ℝ) :
    (ρ : ℂ) * cexp (θ * I) ∈ closedBall (0 : ℂ) R2 := by
  simpa [norm_mul, Complex.norm_exp_ofReal_mul_I, abs_of_pos hρ.1] using hρ.2
