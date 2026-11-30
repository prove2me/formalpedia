-- Prove2me | solution 1 for logHolo_laplacian
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T21:07:14.850004+00:00
-- url     : https://prove2.me/submissions/fdc8ec85-879d-4df6-aa05-f526d3bd3d6a

module
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle
public import Theorems.hex_e6.hex_1b.Thm_logHolo_analytic
public import Theorems.hex_a9.hex_18.Thm_logHolo_eventuallyEq

set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open MeasureTheory Set Real Metric Filter Topology
variable {G : ℂ → ℝ} {a : ℂ → ℂ} {A r : ℝ} {c : ℂ}
theorem _root_.solution (hG : Integrable G) (ha : Measurable a) (hA : ∀ η, ‖a η‖ ≤ A)
    (hrA : r * A < 1) {w : ℂ} (hw : w ∈ ball c r) :
    Laplacian.laplacian (logHolo G a c) w = 0 := by
  have h := (logHolo_analytic hG ha hA hrA hw).harmonicAt_re
  rw [(InnerProductSpace.laplacian_congr_nhds (logHolo_eventuallyEq hG ha hA hrA hw)).self_of_nhds]
  exact h.2.self_of_nhds
