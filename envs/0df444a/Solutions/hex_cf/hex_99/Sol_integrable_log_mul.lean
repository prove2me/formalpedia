-- Prove2me | solution 1 for integrable_log_mul
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T21:02:29.579071+00:00
-- url     : https://prove2.me/submissions/61d3aa76-e5bc-41b6-8fb5-91ab757be7fa

module
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle
public import Theorems.hex_eb.hex_95.Thm_integrableOn_ball_log_norm
public import Theorems.hex_03.hex_c8.Thm_closedBall_subset_ball_sub

set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open MeasureTheory Set Real Metric Filter Topology
open scoped ComplexConjugate
variable {F : ℂ → ℝ} {M ρ : ℝ}
theorem _root_.solution (hf : BddSupp F M ρ) (z : ℂ) :
    Integrable (fun η => Real.log ‖z - η‖ * F η) :=
  hf.integrable_mul measurableSet_ball (integrableOn_ball_sub (integrableOn_ball_log_norm _) z)
    (closedBall_subset_ball_sub le_rfl)
