-- Prove2me | solution 1 for DiskNice.integrableOn_ball_of_continuousOn
-- status  : ACCEPTED   (prove)
-- author  : @HaZeLnU7
-- created : 2026-11-29T18:05:27.650913+00:00
-- url     : https://prove2.me/submissions/63a3a98b-ae0c-41c4-9379-20484204557a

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

theorem solution {f : ℂ → ℝ} (hf : ContinuousOn f (closedBall 0 1)) :
    IntegrableOn f (ball (0 : ℂ) 1) := by
  exact (hf.integrableOn_compact (isCompact_closedBall 0 1)).mono_set ball_subset_closedBall
