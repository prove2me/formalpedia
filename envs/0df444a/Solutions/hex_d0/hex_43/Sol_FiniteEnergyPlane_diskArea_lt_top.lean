-- Prove2me | solution 1 for FiniteEnergyPlane.diskArea_lt_top
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-11T03:11:17.81967+00:00
-- url     : https://prove2.me/submissions/28ed9096-46d3-40b9-b7f5-19dffc785b3b

import Definitions.hex_0a.hex_dc.Def_FiniteEnergyPlane_SpanningDisk
open FiniteEnergyPlane

open MeasureTheory Metric Set Filter Topology
open scoped ContDiff ENNReal NNReal Real

/-- The positive `dλ₀`-area of a `C¹` map on the unit disk is finite. -/
theorem solution (e : ℂ → V 1) (he : ContDiff ℝ 1 e) : diskArea e < ⊤ := by
  have hd : Continuous (fderiv ℝ e) := he.continuous_fderiv one_ne_zero
  have hds : Continuous (ds e) := hd.clm_apply continuous_const
  have hdt : Continuous (dt e) := hd.clm_apply continuous_const
  have hg : Continuous (fun z => omega0 (ds e z) (dt e z)) := by
    unfold omega0 dot
    refine continuous_finsetSum _ (fun k _ => ?_)
    refine Continuous.mul ?_ ((continuous_apply k).comp hdt)
    by_cases h : (k : ℕ) % 2 = 0
    · simp only [j0, h, ↓reduceDIte]; exact ((continuous_apply _).comp hds).neg
    · simp only [j0, h, ↓reduceDIte]; exact (continuous_apply _).comp hds
  unfold diskArea
  exact lt_of_le_of_lt (lintegral_mono_set ball_subset_closedBall)
    (setLIntegral_lt_top_of_isCompact (isCompact_closedBall (0 : ℂ) 1).measure_lt_top.ne (isCompact_closedBall (0 : ℂ) 1)
      (continuous_real_toNNReal.comp hg))


