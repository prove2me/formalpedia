-- Prove2me | solution 1 for exists_finset_isENet_subset_of_totallyBounded
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T11:51:01.821237+00:00
-- url     : https://prove2.me/submissions/8602ca9e-78c5-4aaf-bad5-b3fa70b42fef

import Mathlib.Topology.MetricSpace.Basic
import Mathlib.Topology.MetricSpace.Pseudo.Lemmas
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Pairwise
import Mathlib.Data.Nat.WithBot
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.Analysis.InnerProductSpace.EuclideanDist
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Algebra.BigOperators.Option
import Mathlib.Data.Fintype.Option
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Probability.ProbabilityMassFunction.Basic
import Mathlib.Probability.ProbabilityMassFunction.Integrals
import Mathlib.Probability.Independence.Basic
import Mathlib.Probability.Moments.Variance
import Mathlib.Analysis.Normed.Lp.PiLp
import Definitions.hex_de.hex_10.Def_SLT_CoveringNumber

set_option autoImplicit false
noncomputable section
open Set Metric
open scoped BigOperators
open Classical
variable {A : Type*} [PseudoMetricSpace A]
theorem _root_.solution {eps : ℝ} {s : Set A}
    (heps : 0 < eps) (hs : TotallyBounded s) :
    ∃ t : Finset A, IsENet t eps s ∧ (t : Set A) ⊆ s := by
  obtain ⟨t, ht_sub, ht_finite, ht_cover⟩ := finite_approx_of_totallyBounded hs eps heps
  let t' : Finset A := ht_finite.toFinset
  refine ⟨t', ?_, ?_⟩
  · -- IsENet property
    intro x hx
    have hx_cover := ht_cover hx
    rw [mem_iUnion₂] at hx_cover
    obtain ⟨y, hy_mem, hy_ball⟩ := hx_cover
    refine mem_iUnion₂.mpr ⟨y, ?_, mem_closedBall.mpr (le_of_lt (mem_ball.mp hy_ball))⟩
    exact ht_finite.mem_toFinset.mpr hy_mem
  · -- Subset property
    intro x hx
    simp only [Finset.mem_coe] at hx
    exact ht_sub (ht_finite.mem_toFinset.mp hx)
