-- Prove2me | solution 1 for isENet_of_maximal
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T11:49:33.728924+00:00
-- url     : https://prove2.me/submissions/b4ed4451-f554-4d3a-bed4-1e5a7eb2acc9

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
theorem _root_.solution {t : Finset A} {eps : ℝ} {s : Set A}
    (heps : 0 ≤ eps)
    (hmax : ∀ a ∈ s, a ∉ t → ∃ x ∈ t, dist a x ≤ eps) :
    IsENet t eps s := by
  intro a ha
  by_cases hat : a ∈ t
  · exact mem_iUnion₂.mpr ⟨a, hat, mem_closedBall_self heps⟩
  · obtain ⟨x, hx_mem, hx_dist⟩ := hmax a ha hat
    exact mem_iUnion₂.mpr ⟨x, hx_mem, mem_closedBall.mpr hx_dist⟩
