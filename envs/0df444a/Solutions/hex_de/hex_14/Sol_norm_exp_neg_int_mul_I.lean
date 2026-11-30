-- Prove2me | solution 1 for norm_exp_neg_int_mul_I
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T18:30:25.404214+00:00
-- url     : https://prove2.me/submissions/5acd3a01-ed9f-4fad-af2d-797c15f2e3dd

module
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle

set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open scoped InnerProductSpace ComplexConjugate
open MeasureTheory Set Real Metric Complex Filter Topology
theorem _root_.solution (n : ℤ) (θ : ℝ) : ‖cexp (-(n * θ * I))‖ = 1 := by
  rw [show -((n : ℂ) * θ * I) = ((-(n * θ) : ℝ) : ℂ) * I by push_cast; ring]
  exact Complex.norm_exp_ofReal_mul_I _
