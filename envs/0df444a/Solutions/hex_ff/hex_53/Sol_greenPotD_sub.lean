-- Prove2me | solution 1 for greenPotD_sub
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T19:04:26.026054+00:00
-- url     : https://prove2.me/submissions/f68a99f4-7b01-4df2-96b0-d25e008b8ecd

module
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle
public import Definitions.hex_ba.hex_0c.Def_RequestProject_MainSpectral

set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open MeasureTheory Set Real Metric Filter Topology
open scoped ComplexConjugate InnerProductSpace
theorem _root_.solution {f g : ℂ → ℝ} (hf : MemLp f 2 (volume.restrict (ball (0 : ℂ) 1))) (hg : MemLp g 2 (volume.restrict (ball (0 : ℂ) 1))) {w : ℂ}
    (hw : ‖w‖ ≤ 1) : greenPotD (fun η => f η - g η) w = greenPotD f w - greenPotD g w := by
  unfold greenPotD
  rw [← integral_sub (integrable_diskGreen_mul hf hw) (integrable_diskGreen_mul hg hw)]
  congr 1; funext η; ring
