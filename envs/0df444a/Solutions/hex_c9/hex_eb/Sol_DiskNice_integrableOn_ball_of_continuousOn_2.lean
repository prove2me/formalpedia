-- Prove2me | solution 2 for DiskNice.integrableOn_ball_of_continuousOn
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T18:08:52.609132+00:00
-- url     : https://prove2.me/submissions/9373574a-a83a-4952-934c-3ff77adcb76a

module
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle

set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open MeasureTheory Set Real Metric Filter Topology
open scoped ComplexConjugate InnerProductSpace
open DiskNice
variable {w v : ℂ → ℝ}
namespace DiskNice
theorem _root_.solution {f : ℂ → ℝ} (hf : ContinuousOn f (closedBall 0 1)) :
    IntegrableOn f (ball (0 : ℂ) 1) :=
  (hf.integrableOn_compact (isCompact_closedBall 0 1)).mono_set ball_subset_closedBall
end DiskNice
