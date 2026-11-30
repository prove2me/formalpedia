-- Prove2me | solution 1 for integrableOn_ball_log_norm
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T20:59:17.990128+00:00
-- url     : https://prove2.me/submissions/72313c2c-bafd-49ef-8a12-a58e7d608b99

module
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle
public import Theorems.hex_cc.hex_d0.Thm_t_mul_log_le

set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open MeasureTheory Set Real Metric Filter Topology
theorem _root_.solution (R : ℝ) :
    IntegrableOn (fun y : ℂ => Real.log ‖y‖) (ball 0 R) :=
  integrableOn_ball_radial Real.measurable_log fun _ ht => t_mul_log_le ht
