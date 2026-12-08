-- Prove2me | solution 1 for FiniteEnergyPlane.memLp_four_diskMeasure_of_continuousOn
-- status  : ACCEPTED   (prove)
-- author  : @Mazecto
-- created : 2026-12-08T16:48:37.670607+00:00
-- url     : https://prove2.me/submissions/800a3638-6768-40e5-85f0-5c742cdfffc6

import Definitions.hex_9e.hex_c8.Def_FiniteEnergyPlane_DiskSobolevJets



set_option autoImplicit false

namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal NNReal Real

theorem memLp_four_diskMeasure_of_continuousOn_aux {E : Type*} [NormedAddCommGroup E] (f : ℂ → E)
    (hf : ContinuousOn f (closedBall 0 1)) : MemLp f 4 diskMeasure := by
  obtain ⟨M, hM⟩ := (isCompact_closedBall (0 : ℂ) 1).exists_bound_of_continuousOn hf
  haveI : IsFiniteMeasure diskMeasure := ⟨by simp [diskMeasure, measure_ball_lt_top]⟩
  refine MemLp.of_bound ((hf.mono ball_subset_closedBall).aestronglyMeasurable measurableSet_ball)
    M ?_
  rw [ae_restrict_iff' measurableSet_ball]
  exact ae_of_all _ (fun z hz => hM z (ball_subset_closedBall hz))

end FiniteEnergyPlane

open FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal NNReal Real

theorem solution {E : Type*} [NormedAddCommGroup E] (f : ℂ → E)
    (hf : ContinuousOn f (closedBall 0 1)) : MemLp f 4 diskMeasure :=
  memLp_four_diskMeasure_of_continuousOn_aux f hf
