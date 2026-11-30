-- Prove2me | solution 1 for tendsto_gradReg
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T20:57:20.401537+00:00
-- url     : https://prove2.me/submissions/7c9c56df-31cf-4ee7-ae00-32c98fd3314c

module
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle

set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open MeasureTheory Set Real Metric Filter Topology
open scoped InnerProductSpace
theorem _root_.solution (y : ℂ) :
    Tendsto (fun n : ℕ => gradReg (1 / (n + 1 : ℝ)) y) atTop (𝓝 (gradKer y)) := by
  by_cases h : y = 0
  · simp [h, gradReg, gradKer]
  unfold gradReg gradKer
  refine Tendsto.smul_const ?_ _
  refine Tendsto.inv₀ ?_ (by positivity)
  have : Tendsto (fun n : ℕ => (1 / (n + 1 : ℝ))) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  have := (this.pow 2).const_add (‖y‖ ^ 2)
  simpa using this
