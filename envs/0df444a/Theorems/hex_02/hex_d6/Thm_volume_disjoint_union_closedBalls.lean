-- Prove2me | Theorems.hex_02.hex_d6.Thm_volume_disjoint_union_closedBalls
-- name    : volume_disjoint_union_closedBalls
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T11:49:56.207763+00:00
-- url     : https://prove2.me/theorems/02d6374c-3430-5963-8f4e-c2356879caf7
-- title:
--   volume disjoint union closed Balls: volume disjoint union closed Balls
-- statement:
--   Key volume lemma: The volume of disjoint half-balls equals the sum of individual volumes.
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/CoveringNumber.lean#L359-L367
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/CoveringNumber.lean#L359-L367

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
omit [Nonempty ι]

theorem volume_disjoint_union_closedBalls
    {t : Finset (EuclideanSpace ℝ ι)} {eps : ℝ} (_heps : 0 ≤ eps)
    (hpwd : (t : Set (EuclideanSpace ℝ ι)).PairwiseDisjoint
        (fun x => Metric.closedBall x (eps / 2))) :
    MeasureTheory.volume (⋃ x ∈ t, Metric.closedBall x (eps / 2)) =
    ∑ x ∈ t, MeasureTheory.volume (Metric.closedBall x (eps / 2)) := by sorry
