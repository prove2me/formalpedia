-- Prove2me | solution 1 for continuousOn_dAng_uncurry
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T18:12:28.766886+00:00
-- url     : https://prove2.me/submissions/7465c76b-f34e-4a0a-9a19-bfd6429c595b

module
public import Mathlib
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
public import Theorems.hex_41.hex_1b.Thm_continuousOn_derivG_circ

set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open scoped InnerProductSpace
open MeasureTheory Set Real Metric Complex Filter Topology
variable {G : ℂ → ℂ} (k : ℝ)
theorem _root_.solution (hG : DifferentiableOn ℂ G (ball 0 1)) {b : ℝ} (hb : b < 1) :
    ContinuousOn (fun p : ℝ × ℝ => dAng G p.1 p.2) (Icc 0 b ×ˢ univ) := by
  unfold dAng
  exact ContinuousOn.mul (Continuous.continuousOn (by fun_prop)) (continuousOn_derivG_circ hG hb)
