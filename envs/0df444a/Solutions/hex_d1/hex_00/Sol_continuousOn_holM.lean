-- Prove2me | solution 1 for continuousOn_holM
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T20:39:08.840764+00:00
-- url     : https://prove2.me/submissions/cbc37a3d-b771-460e-ac75-4a0b9a22c624

module
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle
public import Theorems.hex_80.hex_88.Thm_hasDerivWithinAt_holH
public import Theorems.hex_c7.hex_76.Thm_holR_spec
public import Theorems.hex_0f.hex_d0.Thm_seg_mem_ball


set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open scoped InnerProductSpace
open MeasureTheory Set Real Metric Complex Filter Topology
variable {G : ℂ → ℂ} (k : ℝ)
theorem _root_.solution (hG : DifferentiableOn ℂ G (ball 0 1)) :
    ContinuousOn (fun r => holH G k r * star (holR G k r)) (Ico 0 1) := by
  have hRc : ContinuousOn (holR G k) (Ico 0 1) := fun r hr =>
    ((holR_spec k isOpen_ball hG seg_mem_ball).2 r hr).continuousWithinAt
  have hHc : ContinuousOn (holH G k) (Ico 0 1) := fun r hr =>
    (hasDerivWithinAt_holH k hG hr).continuousWithinAt
  exact hHc.mul (continuous_star.comp_continuousOn hRc)
