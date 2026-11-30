-- Prove2me | solution 1 for continuous_gradReg
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T16:48:19.229327+00:00
-- url     : https://prove2.me/submissions/f72116e8-8a88-4452-a8fb-1c44d26a7e1e

module
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle

set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open MeasureTheory Set Real Metric Filter Topology
open scoped InnerProductSpace
theorem _root_.solution {ε : ℝ} (hε : ε ≠ 0) : Continuous (gradReg ε) := by
  unfold gradReg
  refine Continuous.smul (f := fun y : ℂ => (‖y‖ ^ 2 + ε ^ 2)⁻¹) ?_ (innerSL ℝ (E := ℂ)).continuous
  refine Continuous.inv₀ (by fun_prop) fun y => ?_
  positivity
