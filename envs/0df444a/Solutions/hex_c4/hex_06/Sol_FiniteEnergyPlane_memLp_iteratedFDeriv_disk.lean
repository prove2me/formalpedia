-- Prove2me | solution 1 for FiniteEnergyPlane.memLp_iteratedFDeriv_disk
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-08T21:14:49.609274+00:00
-- url     : https://prove2.me/submissions/3006af1b-ecdc-43c5-9664-a478b854a618

import Definitions.hex_9e.hex_c8.Def_FiniteEnergyPlane_DiskSobolevJets
open FiniteEnergyPlane

open MeasureTheory Metric Filter Topology Set
open scoped ContDiff ENNReal NNReal

/-- Derivatives of a map smooth on the closed disk are in `L⁴` of the open disk. -/
theorem solution {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {g : ℂ → X} {n : WithTop ℕ∞} (hg : ContDiffOn ℝ n g (closedBall 0 1)) {m : ℕ}
    (hm : (m : WithTop ℕ∞) ≤ n) : MemLp (iteratedFDeriv ℝ m g) 4 diskMeasure := by
  have hU : UniqueDiffOn ℝ (closedBall (0:ℂ) 1) :=
    uniqueDiffOn_convex (convex_closedBall 0 1) (by
      rw [interior_closedBall (0:ℂ) one_ne_zero]; exact ⟨0, mem_ball_self one_pos⟩)
  have hcont : ContinuousOn (iteratedFDerivWithin ℝ m g (closedBall 0 1)) (closedBall 0 1) :=
    hg.continuousOn_iteratedFDerivWithin hm hU
  have heq : ∀ x ∈ ball (0:ℂ) 1,
      iteratedFDerivWithin ℝ m g (closedBall 0 1) x = iteratedFDeriv ℝ m g x := by
    intro x hx
    have hnhds : closedBall (0:ℂ) 1 ∈ 𝓝 x :=
      Filter.mem_of_superset (isOpen_ball.mem_nhds hx) ball_subset_closedBall
    exact iteratedFDerivWithin_eq_iteratedFDeriv hU ((hg.contDiffAt hnhds).of_le hm)
      (ball_subset_closedBall hx)
  obtain ⟨C, hC⟩ := (isCompact_closedBall (0:ℂ) 1).exists_bound_of_continuousOn hcont
  have hcont' : ContinuousOn (iteratedFDeriv ℝ m g) (ball 0 1) :=
    (hcont.mono ball_subset_closedBall).congr (fun x hx => (heq x hx).symm)
  haveI : IsFiniteMeasure diskMeasure := ⟨by
    simp only [diskMeasure, Measure.restrict_apply_univ]; exact measure_ball_lt_top⟩
  refine MemLp.of_bound (hcont'.aestronglyMeasurable measurableSet_ball) C ?_
  refine ae_restrict_of_forall_mem measurableSet_ball (fun x hx => ?_)
  rw [← heq x hx]
  exact hC x (ball_subset_closedBall hx)


