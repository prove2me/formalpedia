-- Prove2me | solution 1 for logHolo_analytic
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T21:06:13.413761+00:00
-- url     : https://prove2.me/submissions/e73062a9-cfd2-4419-a634-686b45e423d1

module
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle
public import Theorems.hex_1d.hex_74.Thm_hasDerivAt_logHoloC

set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open MeasureTheory Set Real Metric Filter Topology
variable {G : ℂ → ℝ} {a : ℂ → ℂ} {A r : ℝ} {c : ℂ}
theorem _root_.solution (hG : Integrable G) (ha : Measurable a) (hA : ∀ η, ‖a η‖ ≤ A)
    (hrA : r * A < 1) {w : ℂ} (hw : w ∈ ball c r) : AnalyticAt ℂ (logHoloC G a c) w := by
  have hd : DifferentiableOn ℂ (logHoloC G a c) (ball c r) := fun x hx =>
    (hasDerivAt_logHoloC hG ha hA hrA hx).differentiableAt.differentiableWithinAt
  exact hd.analyticAt (isOpen_ball.mem_nhds hw)
