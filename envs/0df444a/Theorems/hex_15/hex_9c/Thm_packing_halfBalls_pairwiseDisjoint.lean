-- Prove2me | Theorems.hex_15.hex_9c.Thm_packing_halfBalls_pairwiseDisjoint
-- name    : packing_halfBalls_pairwiseDisjoint
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T11:49:47.02015+00:00
-- url     : https://prove2.me/theorems/159cfdf4-197f-5dae-9371-64101d365cd8
-- title:
--   packing half Balls pairwise Disjoint: packing half Balls pairwise Disjoint
-- statement:
--   For a packing, the half-radius balls around distinct points are pairwise disjoint.
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/CoveringNumber.lean#L323-L329
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/CoveringNumber.lean#L323-L329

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
open MeasureTheory Finset
variable {ι : Type*} [Fintype ι] [Nonempty ι]

theorem packing_halfBalls_pairwiseDisjoint {E : Type*} [PseudoMetricSpace E]
    {t : Finset E} {eps : ℝ} {s : Set E}
    (heps : 0 ≤ eps) (hpacking : IsPacking t eps s) :
    (t : Set E).PairwiseDisjoint (fun x => Metric.closedBall x (eps / 2)) := by sorry
