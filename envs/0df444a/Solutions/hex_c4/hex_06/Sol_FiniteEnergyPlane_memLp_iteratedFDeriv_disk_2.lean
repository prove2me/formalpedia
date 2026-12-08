-- Prove2me | solution 2 for FiniteEnergyPlane.memLp_iteratedFDeriv_disk
-- status  : ACCEPTED   (prove)
-- author  : @Secousses
-- created : 2026-12-08T21:22:15.451313+00:00
-- url     : https://prove2.me/submissions/5a56933e-71ef-4663-99c6-89e879870a23

import Definitions.hex_9e.hex_c8.Def_FiniteEnergyPlane_DiskSobolevJets

open MeasureTheory Metric Filter Topology Set FiniteEnergyPlane
open scoped ContDiff ENNReal NNReal

theorem solution {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {g : ℂ → X} {n : WithTop ℕ∞} (hg : ContDiffOn ℝ n g (closedBall 0 1)) {m : ℕ}
    (hm : (m : WithTop ℕ∞) ≤ n) : MemLp (iteratedFDeriv ℝ m g) 4 diskMeasure := by
  have huniq : UniqueDiffOn ℝ (closedBall (0 : ℂ) 1) :=
    uniqueDiffOn_convex (convex_closedBall (0 : ℂ) 1)
      ⟨0, interior_maximal ball_subset_closedBall isOpen_ball (by simp)⟩
  haveI : IsFiniteMeasure diskMeasure := ⟨by
    rw [diskMeasure, Measure.restrict_apply_univ]
    exact measure_ball_lt_top⟩
  have hcontW : ContinuousOn (iteratedFDerivWithin ℝ m g (closedBall 0 1))
      (closedBall 0 1) :=
    hg.continuousOn_iteratedFDerivWithin hm huniq
  obtain ⟨C, hC⟩ := (isCompact_closedBall (0 : ℂ) 1).exists_bound_of_continuousOn hcontW
  have heq : ∀ x ∈ ball (0 : ℂ) 1,
      iteratedFDeriv ℝ m g x = iteratedFDerivWithin ℝ m g (closedBall 0 1) x := by
    intro x hx
    have hnhds : closedBall (0 : ℂ) 1 ∈ 𝓝 x :=
      mem_nhds_iff.mpr ⟨ball 0 1, ball_subset_closedBall, isOpen_ball, hx⟩
    have hAt : ContDiffAt ℝ m g x := (hg.contDiffAt hnhds).of_le hm
    exact (iteratedFDerivWithin_eq_iteratedFDeriv huniq hAt
      (ball_subset_closedBall hx)).symm
  have haesm : AEStronglyMeasurable (iteratedFDeriv ℝ m g) diskMeasure := by
    refine (hcontW.aestronglyMeasurable_of_subset_isCompact
      (isCompact_closedBall (0 : ℂ) 1) measurableSet_ball
      ball_subset_closedBall).congr ?_
    exact (ae_restrict_mem measurableSet_ball).mono fun x hx => (heq x hx).symm
  refine MemLp.of_bound haesm C ?_
  filter_upwards [ae_restrict_mem measurableSet_ball] with x hx
  rw [heq x hx]
  exact hC x (ball_subset_closedBall hx)
