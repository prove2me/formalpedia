-- Prove2me | solution 1 for HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainGeometryFinal.PeaksCell5.coverage
-- status  : ACCEPTED   (prove)
-- author  : @savarin
-- created : 2026-12-18T04:57:52.122499+00:00
-- url     : https://prove2.me/submissions/f3ea1468-5fd8-48c5-9081-2d5b716b40d7

import Definitions.hex_a9.hex_c9.Def_HlawkaDiagonal_v1_Data_FinalSupport_AboveExponent_Checks_MainGeometryFinal_PeaksCell5Final
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.DerivativeTest
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Convex.Combination
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Convex.Function
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.Analysis.Convex.StdSimplex
import Mathlib.Analysis.InnerProductSpace.NormPow
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Analysis.Normed.Lp.PiLp
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Fintype.Fin
import Mathlib.Data.List.GetD
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Data.Real.Archimedean
import Mathlib.Data.Real.Basic
import Mathlib.Data.Sign.Basic
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.Lebesgue.Integral
import Mathlib.Tactic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Module
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Instances.Sign
import Mathlib.Topology.MetricSpace.Pseudo.Defs
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Order.OrderClosed
set_option autoImplicit false
open scoped BigOperators Topology ContDiff

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainGeometryFinal.PeaksCell5

set_option maxHeartbeats 0 in
private theorem tetra0 (a b m : ℝ)
    (hq0 : 0 ≤ (-10 : ℝ) * a + (10 : ℝ))
    (hq1 : 0 ≤ (10 / 3 : ℝ) * a + (10 / 3 : ℝ) * b + (-17 / 3 : ℝ))
    (hq2 : 0 ≤ (5 / 3 : ℝ) * a + (-10 / 3 : ℝ) * b + (5 / 2 : ℝ) * m + (-5 / 6 : ℝ))
    (hq3 : 0 ≤ (5 : ℝ) * a + (-5 / 2 : ℝ) * m + (-5 / 2 : ℝ))
    : ∃ w : Fin 6 → ℝ, (∀ i, 0 ≤ w i) ∧ (∑ i, w i) = 1 ∧
      (∑ i, w i * vertices i 0) = a ∧ (∑ i, w i * vertices i 1) = b ∧
      (∑ i, w i * vertices i 2) = m := by
  simp only [vertices]
  refine ⟨![(-5 / 3 : ℝ) * a + (5 / 3 : ℝ), (-5 / 3 : ℝ) * a + (5 / 3 : ℝ), (10 / 3 : ℝ) * a + (-5 / 2 : ℝ) * m + (-5 / 6 : ℝ), (-10 / 3 : ℝ) * b + (5 / 2 : ℝ) * m + (5 / 6 : ℝ), (-5 / 3 : ℝ) * a + (5 / 3 : ℝ), (5 / 3 : ℝ) * a + (10 / 3 : ℝ) * b + (-4 : ℝ)], ?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i <;> simp only [Matrix.cons_val_zero', Matrix.cons_val_succ', Matrix.cons_val_fin_one] <;> linarith only [hq0, hq1, hq2, hq3]
  · norm_num [Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four, Matrix.head_cons, Matrix.tail_cons, Fin.sum_univ_succ, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] <;> ring
  · norm_num [Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four, Matrix.head_cons, Matrix.tail_cons, Fin.sum_univ_succ, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] <;> ring
  · norm_num [Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four, Matrix.head_cons, Matrix.tail_cons, Fin.sum_univ_succ, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] <;> ring
  · norm_num [Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four, Matrix.head_cons, Matrix.tail_cons, Fin.sum_univ_succ, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] <;> ring
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainGeometryFinal.PeaksCell5

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainGeometryFinal.PeaksCell5

set_option maxHeartbeats 0 in
private theorem tetra1 (a b m : ℝ)
    (hq0 : 0 ≤ (-10 : ℝ) * a + (10 : ℝ))
    (hq1 : 0 ≤ (5 : ℝ) * a + (5 / 2 : ℝ) * m + (-13 / 2 : ℝ))
    (hq2 : 0 ≤ (20 / 3 : ℝ) * a + (-10 / 3 : ℝ) * b + (-10 / 3 : ℝ))
    (hq3 : 0 ≤ (-5 / 3 : ℝ) * a + (10 / 3 : ℝ) * b + (-5 / 2 : ℝ) * m + (5 / 6 : ℝ))
    : ∃ w : Fin 6 → ℝ, (∀ i, 0 ≤ w i) ∧ (∑ i, w i) = 1 ∧
      (∑ i, w i * vertices i 0) = a ∧ (∑ i, w i * vertices i 1) = b ∧
      (∑ i, w i * vertices i 2) = m := by
  simp only [vertices]
  refine ⟨![(-5 / 3 : ℝ) * a + (5 / 3 : ℝ), (-5 / 3 : ℝ) * a + (5 / 3 : ℝ), (5 : ℝ) * a + (-10 / 3 : ℝ) * b + (-5 / 3 : ℝ), (-5 / 3 : ℝ) * a + (5 / 3 : ℝ), (-10 / 3 : ℝ) * a + (10 / 3 : ℝ) * b + (-5 / 2 : ℝ) * m + (5 / 2 : ℝ), (10 / 3 : ℝ) * a + (5 / 2 : ℝ) * m + (-29 / 6 : ℝ)], ?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i <;> simp only [Matrix.cons_val_zero', Matrix.cons_val_succ', Matrix.cons_val_fin_one] <;> linarith only [hq0, hq1, hq2, hq3]
  · norm_num [Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four, Matrix.head_cons, Matrix.tail_cons, Fin.sum_univ_succ, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] <;> ring
  · norm_num [Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four, Matrix.head_cons, Matrix.tail_cons, Fin.sum_univ_succ, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] <;> ring
  · norm_num [Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four, Matrix.head_cons, Matrix.tail_cons, Fin.sum_univ_succ, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] <;> ring
  · norm_num [Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four, Matrix.head_cons, Matrix.tail_cons, Fin.sum_univ_succ, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] <;> ring
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainGeometryFinal.PeaksCell5

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainGeometryFinal.PeaksCell5

set_option maxHeartbeats 0 in
private theorem tetra2 (a b m : ℝ)
    (hq0 : 0 ≤ (10 : ℝ) * b + (-7 : ℝ))
    (hq1 : 0 ≤ (10 / 3 : ℝ) * a + (-20 / 3 : ℝ) * b + (7 / 3 : ℝ))
    (hq2 : 0 ≤ (-10 / 3 : ℝ) * a + (5 / 3 : ℝ) * b + (5 / 2 : ℝ) * m + (-1 / 3 : ℝ))
    (hq3 : 0 ≤ (-5 : ℝ) * b + (-5 / 2 : ℝ) * m + (6 : ℝ))
    : ∃ w : Fin 6 → ℝ, (∀ i, 0 ≤ w i) ∧ (∑ i, w i) = 1 ∧
      (∑ i, w i * vertices i 0) = a ∧ (∑ i, w i * vertices i 1) = b ∧
      (∑ i, w i * vertices i 2) = m := by
  simp only [vertices]
  refine ⟨![(-10 / 3 : ℝ) * b + (-5 / 2 : ℝ) * m + (29 / 6 : ℝ), (-10 / 3 : ℝ) * a + (10 / 3 : ℝ) * b + (5 / 2 : ℝ) * m + (-3 / 2 : ℝ), (5 / 3 : ℝ) * b + (-7 / 6 : ℝ), (10 / 3 : ℝ) * a + (-5 : ℝ) * b + (7 / 6 : ℝ), (5 / 3 : ℝ) * b + (-7 / 6 : ℝ), (5 / 3 : ℝ) * b + (-7 / 6 : ℝ)], ?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i <;> simp only [Matrix.cons_val_zero', Matrix.cons_val_succ', Matrix.cons_val_fin_one] <;> linarith only [hq0, hq1, hq2, hq3]
  · norm_num [Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four, Matrix.head_cons, Matrix.tail_cons, Fin.sum_univ_succ, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] <;> ring
  · norm_num [Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four, Matrix.head_cons, Matrix.tail_cons, Fin.sum_univ_succ, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] <;> ring
  · norm_num [Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four, Matrix.head_cons, Matrix.tail_cons, Fin.sum_univ_succ, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] <;> ring
  · norm_num [Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four, Matrix.head_cons, Matrix.tail_cons, Fin.sum_univ_succ, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] <;> ring
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainGeometryFinal.PeaksCell5

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainGeometryFinal.PeaksCell5

set_option maxHeartbeats 0 in
private theorem tetra3 (a b m : ℝ)
    (hq0 : 0 ≤ (10 : ℝ) * b + (-7 : ℝ))
    (hq1 : 0 ≤ (-5 : ℝ) * b + (5 / 2 : ℝ) * m + (2 : ℝ))
    (hq2 : 0 ≤ (-10 / 3 : ℝ) * a + (-10 / 3 : ℝ) * b + (17 / 3 : ℝ))
    (hq3 : 0 ≤ (10 / 3 : ℝ) * a + (-5 / 3 : ℝ) * b + (-5 / 2 : ℝ) * m + (1 / 3 : ℝ))
    : ∃ w : Fin 6 → ℝ, (∀ i, 0 ≤ w i) ∧ (∑ i, w i) = 1 ∧
      (∑ i, w i * vertices i 0) = a ∧ (∑ i, w i * vertices i 1) = b ∧
      (∑ i, w i * vertices i 2) = m := by
  simp only [vertices]
  refine ⟨![(-10 / 3 : ℝ) * a + (-5 / 3 : ℝ) * b + (9 / 2 : ℝ), (5 / 3 : ℝ) * b + (-7 / 6 : ℝ), (10 / 3 : ℝ) * a + (-5 / 2 : ℝ) * m + (-5 / 6 : ℝ), (-10 / 3 : ℝ) * b + (5 / 2 : ℝ) * m + (5 / 6 : ℝ), (5 / 3 : ℝ) * b + (-7 / 6 : ℝ), (5 / 3 : ℝ) * b + (-7 / 6 : ℝ)], ?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i <;> simp only [Matrix.cons_val_zero', Matrix.cons_val_succ', Matrix.cons_val_fin_one] <;> linarith only [hq0, hq1, hq2, hq3]
  · norm_num [Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four, Matrix.head_cons, Matrix.tail_cons, Fin.sum_univ_succ, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] <;> ring
  · norm_num [Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four, Matrix.head_cons, Matrix.tail_cons, Fin.sum_univ_succ, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] <;> ring
  · norm_num [Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four, Matrix.head_cons, Matrix.tail_cons, Fin.sum_univ_succ, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] <;> ring
  · norm_num [Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four, Matrix.head_cons, Matrix.tail_cons, Fin.sum_univ_succ, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] <;> ring
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainGeometryFinal.PeaksCell5

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainGeometryFinal.PeaksCell5

set_option maxHeartbeats 0 in
private theorem tetra4 (a b m : ℝ)
    (hq0 : 0 ≤ (5 : ℝ) * m + (-3 : ℝ))
    (hq1 : 0 ≤ (10 / 3 : ℝ) * b + (-5 / 3 : ℝ) * m + (-4 / 3 : ℝ))
    (hq2 : 0 ≤ (-10 / 3 : ℝ) * a + (-5 / 3 : ℝ) * m + (13 / 3 : ℝ))
    (hq3 : 0 ≤ (10 / 3 : ℝ) * a + (-10 / 3 : ℝ) * b + (-5 / 3 : ℝ) * m + (1 : ℝ))
    : ∃ w : Fin 6 → ℝ, (∀ i, 0 ≤ w i) ∧ (∑ i, w i) = 1 ∧
      (∑ i, w i * vertices i 0) = a ∧ (∑ i, w i * vertices i 1) = b ∧
      (∑ i, w i * vertices i 2) = m := by
  simp only [vertices]
  refine ⟨![(-10 / 3 : ℝ) * a + (-5 / 6 : ℝ) * m + (23 / 6 : ℝ), (5 / 6 : ℝ) * m + (-1 / 2 : ℝ), (10 / 3 : ℝ) * a + (-10 / 3 : ℝ) * b + (-5 / 6 : ℝ) * m + (1 / 2 : ℝ), (5 / 6 : ℝ) * m + (-1 / 2 : ℝ), (10 / 3 : ℝ) * b + (-5 / 6 : ℝ) * m + (-11 / 6 : ℝ), (5 / 6 : ℝ) * m + (-1 / 2 : ℝ)], ?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i <;> simp only [Matrix.cons_val_zero', Matrix.cons_val_succ', Matrix.cons_val_fin_one] <;> linarith only [hq0, hq1, hq2, hq3]
  · norm_num [Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four, Matrix.head_cons, Matrix.tail_cons, Fin.sum_univ_succ, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] <;> ring
  · norm_num [Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four, Matrix.head_cons, Matrix.tail_cons, Fin.sum_univ_succ, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] <;> ring
  · norm_num [Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four, Matrix.head_cons, Matrix.tail_cons, Fin.sum_univ_succ, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] <;> ring
  · norm_num [Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four, Matrix.head_cons, Matrix.tail_cons, Fin.sum_univ_succ, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] <;> ring
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainGeometryFinal.PeaksCell5

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainGeometryFinal.PeaksCell5

set_option maxHeartbeats 0 in
private theorem tetra5 (a b m : ℝ)
    (hq0 : 0 ≤ (-5 : ℝ) * m + (5 : ℝ))
    (hq1 : 0 ≤ (10 / 3 : ℝ) * b + (5 / 3 : ℝ) * m + (-4 : ℝ))
    (hq2 : 0 ≤ (-10 / 3 : ℝ) * a + (5 / 3 : ℝ) * m + (5 / 3 : ℝ))
    (hq3 : 0 ≤ (10 / 3 : ℝ) * a + (-10 / 3 : ℝ) * b + (5 / 3 : ℝ) * m + (-5 / 3 : ℝ))
    : ∃ w : Fin 6 → ℝ, (∀ i, 0 ≤ w i) ∧ (∑ i, w i) = 1 ∧
      (∑ i, w i * vertices i 0) = a ∧ (∑ i, w i * vertices i 1) = b ∧
      (∑ i, w i * vertices i 2) = m := by
  simp only [vertices]
  refine ⟨![(-5 / 6 : ℝ) * m + (5 / 6 : ℝ), (-10 / 3 : ℝ) * a + (5 / 6 : ℝ) * m + (5 / 2 : ℝ), (-5 / 6 : ℝ) * m + (5 / 6 : ℝ), (10 / 3 : ℝ) * a + (-10 / 3 : ℝ) * b + (5 / 6 : ℝ) * m + (-5 / 6 : ℝ), (-5 / 6 : ℝ) * m + (5 / 6 : ℝ), (10 / 3 : ℝ) * b + (5 / 6 : ℝ) * m + (-19 / 6 : ℝ)], ?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i <;> simp only [Matrix.cons_val_zero', Matrix.cons_val_succ', Matrix.cons_val_fin_one] <;> linarith only [hq0, hq1, hq2, hq3]
  · norm_num [Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four, Matrix.head_cons, Matrix.tail_cons, Fin.sum_univ_succ, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] <;> ring
  · norm_num [Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four, Matrix.head_cons, Matrix.tail_cons, Fin.sum_univ_succ, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] <;> ring
  · norm_num [Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four, Matrix.head_cons, Matrix.tail_cons, Fin.sum_univ_succ, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] <;> ring
  · norm_num [Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four, Matrix.head_cons, Matrix.tail_cons, Fin.sum_univ_succ, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] <;> ring
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainGeometryFinal.PeaksCell5

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainGeometryFinal.PeaksCell5

set_option maxHeartbeats 0 in
private theorem tetra6 (a b m : ℝ)
    (hq0 : 0 ≤ (10 : ℝ) * a + (-10 : ℝ) * b + (0 : ℝ))
    (hq1 : 0 ≤ (-10 / 3 : ℝ) * a + (20 / 3 : ℝ) * b + (-7 / 3 : ℝ))
    (hq2 : 0 ≤ (-5 / 3 : ℝ) * a + (-5 / 3 : ℝ) * b + (5 / 2 : ℝ) * m + (5 / 6 : ℝ))
    (hq3 : 0 ≤ (-5 : ℝ) * a + (5 : ℝ) * b + (-5 / 2 : ℝ) * m + (5 / 2 : ℝ))
    : ∃ w : Fin 6 → ℝ, (∀ i, 0 ≤ w i) ∧ (∑ i, w i) = 1 ∧
      (∑ i, w i * vertices i 0) = a ∧ (∑ i, w i * vertices i 1) = b ∧
      (∑ i, w i * vertices i 2) = m := by
  simp only [vertices]
  refine ⟨![(-10 / 3 : ℝ) * a + (10 / 3 : ℝ) * b + (-5 / 2 : ℝ) * m + (5 / 2 : ℝ), (-10 / 3 : ℝ) * b + (5 / 2 : ℝ) * m + (5 / 6 : ℝ), (5 / 3 : ℝ) * a + (-5 / 3 : ℝ) * b + (0 : ℝ), (5 / 3 : ℝ) * a + (-5 / 3 : ℝ) * b + (0 : ℝ), (5 / 3 : ℝ) * a + (-5 / 3 : ℝ) * b + (0 : ℝ), (-5 / 3 : ℝ) * a + (5 : ℝ) * b + (-7 / 3 : ℝ)], ?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i <;> simp only [Matrix.cons_val_zero', Matrix.cons_val_succ', Matrix.cons_val_fin_one] <;> linarith only [hq0, hq1, hq2, hq3]
  · norm_num [Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four, Matrix.head_cons, Matrix.tail_cons, Fin.sum_univ_succ, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] <;> ring
  · norm_num [Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four, Matrix.head_cons, Matrix.tail_cons, Fin.sum_univ_succ, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] <;> ring
  · norm_num [Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four, Matrix.head_cons, Matrix.tail_cons, Fin.sum_univ_succ, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] <;> ring
  · norm_num [Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four, Matrix.head_cons, Matrix.tail_cons, Fin.sum_univ_succ, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] <;> ring
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainGeometryFinal.PeaksCell5

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainGeometryFinal.PeaksCell5

set_option maxHeartbeats 0 in
private theorem tetra7 (a b m : ℝ)
    (hq0 : 0 ≤ (10 : ℝ) * a + (-10 : ℝ) * b + (0 : ℝ))
    (hq1 : 0 ≤ (-5 : ℝ) * a + (5 : ℝ) * b + (5 / 2 : ℝ) * m + (-3 / 2 : ℝ))
    (hq2 : 0 ≤ (-20 / 3 : ℝ) * a + (10 / 3 : ℝ) * b + (10 / 3 : ℝ))
    (hq3 : 0 ≤ (5 / 3 : ℝ) * a + (5 / 3 : ℝ) * b + (-5 / 2 : ℝ) * m + (-5 / 6 : ℝ))
    : ∃ w : Fin 6 → ℝ, (∀ i, 0 ≤ w i) ∧ (∑ i, w i) = 1 ∧
      (∑ i, w i * vertices i 0) = a ∧ (∑ i, w i * vertices i 1) = b ∧
      (∑ i, w i * vertices i 2) = m := by
  simp only [vertices]
  refine ⟨![(-5 : ℝ) * a + (5 / 3 : ℝ) * b + (10 / 3 : ℝ), (5 / 3 : ℝ) * a + (-5 / 3 : ℝ) * b + (0 : ℝ), (5 / 3 : ℝ) * a + (-5 / 3 : ℝ) * b + (0 : ℝ), (5 / 3 : ℝ) * a + (-5 / 3 : ℝ) * b + (0 : ℝ), (10 / 3 : ℝ) * a + (-5 / 2 : ℝ) * m + (-5 / 6 : ℝ), (-10 / 3 : ℝ) * a + (10 / 3 : ℝ) * b + (5 / 2 : ℝ) * m + (-3 / 2 : ℝ)], ?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i <;> simp only [Matrix.cons_val_zero', Matrix.cons_val_succ', Matrix.cons_val_fin_one] <;> linarith only [hq0, hq1, hq2, hq3]
  · norm_num [Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four, Matrix.head_cons, Matrix.tail_cons, Fin.sum_univ_succ, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] <;> ring
  · norm_num [Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four, Matrix.head_cons, Matrix.tail_cons, Fin.sum_univ_succ, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] <;> ring
  · norm_num [Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four, Matrix.head_cons, Matrix.tail_cons, Fin.sum_univ_succ, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] <;> ring
  · norm_num [Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four, Matrix.head_cons, Matrix.tail_cons, Fin.sum_univ_succ, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] <;> ring
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainGeometryFinal.PeaksCell5

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainGeometryFinal.PeaksCell5

set_option maxHeartbeats 0 in
theorem _root_.solution (a b m : ℝ)
    (h0 : (7 / 10 : ℝ) ≤ (1 : ℝ) * a + (0 : ℝ))
    (h1 : (-1 : ℝ) ≤ (-1 : ℝ) * a + (0 : ℝ))
    (h2 : (7 / 10 : ℝ) ≤ (1 : ℝ) * b + (0 : ℝ))
    (h3 : (-1 : ℝ) ≤ (-1 : ℝ) * b + (0 : ℝ))
    (h4 : (3 / 5 : ℝ) ≤ (1 : ℝ) * m + (0 : ℝ))
    (h5 : (-1 : ℝ) ≤ (-1 : ℝ) * m + (0 : ℝ))
    (h6 : (0 : ℝ) ≤ (1 : ℝ) * a + (-1 : ℝ) * b + (0 : ℝ))
    : ∃ w : Fin 6 → ℝ, (∀ i, 0 ≤ w i) ∧ (∑ i, w i) = 1 ∧
      (∑ i, w i * vertices i 0) = a ∧ (∑ i, w i * vertices i 1) = b ∧
      (∑ i, w i * vertices i 2) = m := by
  simp only [vertices]
  by_cases hs1 : 0 ≤ (10 / 3 : ℝ) * a + (10 / 3 : ℝ) * b + (-17 / 3 : ℝ)
  ·
    by_cases hs2 : 0 ≤ (5 / 3 : ℝ) * a + (-10 / 3 : ℝ) * b + (5 / 2 : ℝ) * m + (-5 / 6 : ℝ)
    ·
      by_cases hs3 : 0 ≤ (5 : ℝ) * a + (-5 / 2 : ℝ) * m + (-5 / 2 : ℝ)
      ·
        have hq0 : 0 ≤ (-10 : ℝ) * a + (10 : ℝ) := by first | assumption | linarith
        have hq1 : 0 ≤ (10 / 3 : ℝ) * a + (10 / 3 : ℝ) * b + (-17 / 3 : ℝ) := by first | assumption | linarith
        have hq2 : 0 ≤ (5 / 3 : ℝ) * a + (-10 / 3 : ℝ) * b + (5 / 2 : ℝ) * m + (-5 / 6 : ℝ) := by first | assumption | linarith
        have hq3 : 0 ≤ (5 : ℝ) * a + (-5 / 2 : ℝ) * m + (-5 / 2 : ℝ) := by first | assumption | linarith
        exact tetra0 a b m hq0 hq1 hq2 hq3
      ·
        by_cases hs5 : 0 ≤ (20 / 3 : ℝ) * a + (-10 / 3 : ℝ) * b + (-10 / 3 : ℝ)
        ·
          have hq0 : 0 ≤ (-5 : ℝ) * m + (5 : ℝ) := by first | assumption | linarith
          have hq1 : 0 ≤ (10 / 3 : ℝ) * b + (5 / 3 : ℝ) * m + (-4 : ℝ) := by first | assumption | linarith
          have hq2 : 0 ≤ (-10 / 3 : ℝ) * a + (5 / 3 : ℝ) * m + (5 / 3 : ℝ) := by first | assumption | linarith
          have hq3 : 0 ≤ (10 / 3 : ℝ) * a + (-10 / 3 : ℝ) * b + (5 / 3 : ℝ) * m + (-5 / 3 : ℝ) := by first | assumption | linarith
          exact tetra5 a b m hq0 hq1 hq2 hq3
        ·
          by_cases hs7 : 0 ≤ (10 / 3 : ℝ) * a + (-20 / 3 : ℝ) * b + (7 / 3 : ℝ)
          ·
            have hq0 : 0 ≤ (-5 : ℝ) * m + (5 : ℝ) := by first | assumption | linarith
            have hq1 : 0 ≤ (10 / 3 : ℝ) * b + (5 / 3 : ℝ) * m + (-4 : ℝ) := by first | assumption | linarith
            have hq2 : 0 ≤ (-10 / 3 : ℝ) * a + (5 / 3 : ℝ) * m + (5 / 3 : ℝ) := by first | assumption | linarith
            have hq3 : 0 ≤ (10 / 3 : ℝ) * a + (-10 / 3 : ℝ) * b + (5 / 3 : ℝ) * m + (-5 / 3 : ℝ) := by first | assumption | linarith
            exact tetra5 a b m hq0 hq1 hq2 hq3
          ·
            by_cases hs9 : 0 ≤ (-5 : ℝ) * b + (5 / 2 : ℝ) * m + (2 : ℝ)
            ·
              by_cases hs10 : 0 ≤ (-10 / 3 : ℝ) * a + (-10 / 3 : ℝ) * b + (17 / 3 : ℝ)
              ·
                by_cases hs11 : 0 ≤ (10 / 3 : ℝ) * a + (-5 / 3 : ℝ) * b + (-5 / 2 : ℝ) * m + (1 / 3 : ℝ)
                ·
                  have hq0 : 0 ≤ (10 : ℝ) * b + (-7 : ℝ) := by first | assumption | linarith
                  have hq1 : 0 ≤ (-5 : ℝ) * b + (5 / 2 : ℝ) * m + (2 : ℝ) := by first | assumption | linarith
                  have hq2 : 0 ≤ (-10 / 3 : ℝ) * a + (-10 / 3 : ℝ) * b + (17 / 3 : ℝ) := by first | assumption | linarith
                  have hq3 : 0 ≤ (10 / 3 : ℝ) * a + (-5 / 3 : ℝ) * b + (-5 / 2 : ℝ) * m + (1 / 3 : ℝ) := by first | assumption | linarith
                  exact tetra3 a b m hq0 hq1 hq2 hq3
                ·
                  by_cases hs13 : 0 ≤ (10 / 3 : ℝ) * b + (-5 / 3 : ℝ) * m + (-4 / 3 : ℝ)
                  ·
                    have hq0 : 0 ≤ (10 : ℝ) * a + (-10 : ℝ) * b + (0 : ℝ) := by first | assumption | linarith
                    have hq1 : 0 ≤ (-10 / 3 : ℝ) * a + (20 / 3 : ℝ) * b + (-7 / 3 : ℝ) := by first | assumption | linarith
                    have hq2 : 0 ≤ (-5 / 3 : ℝ) * a + (-5 / 3 : ℝ) * b + (5 / 2 : ℝ) * m + (5 / 6 : ℝ) := by first | assumption | linarith
                    have hq3 : 0 ≤ (-5 : ℝ) * a + (5 : ℝ) * b + (-5 / 2 : ℝ) * m + (5 / 2 : ℝ) := by first | assumption | linarith
                    exact tetra6 a b m hq0 hq1 hq2 hq3
                  ·
                    by_cases hs15 : 0 ≤ (10 / 3 : ℝ) * a + (-10 / 3 : ℝ) * b + (5 / 3 : ℝ) * m + (-5 / 3 : ℝ)
                    ·
                      have hq0 : 0 ≤ (-5 : ℝ) * m + (5 : ℝ) := by first | assumption | linarith
                      have hq1 : 0 ≤ (10 / 3 : ℝ) * b + (5 / 3 : ℝ) * m + (-4 : ℝ) := by first | assumption | linarith
                      have hq2 : 0 ≤ (-10 / 3 : ℝ) * a + (5 / 3 : ℝ) * m + (5 / 3 : ℝ) := by first | assumption | linarith
                      have hq3 : 0 ≤ (10 / 3 : ℝ) * a + (-10 / 3 : ℝ) * b + (5 / 3 : ℝ) * m + (-5 / 3 : ℝ) := by first | assumption | linarith
                      exact tetra5 a b m hq0 hq1 hq2 hq3
                    ·
                      have hq0 : 0 ≤ (10 : ℝ) * a + (-10 : ℝ) * b + (0 : ℝ) := by first | assumption | linarith
                      have hq1 : 0 ≤ (-10 / 3 : ℝ) * a + (20 / 3 : ℝ) * b + (-7 / 3 : ℝ) := by first | assumption | linarith
                      have hq2 : 0 ≤ (-5 / 3 : ℝ) * a + (-5 / 3 : ℝ) * b + (5 / 2 : ℝ) * m + (5 / 6 : ℝ) := by first | assumption | linarith
                      have hq3 : 0 ≤ (-5 : ℝ) * a + (5 : ℝ) * b + (-5 / 2 : ℝ) * m + (5 / 2 : ℝ) := by first | assumption | linarith
                      exact tetra6 a b m hq0 hq1 hq2 hq3
              ·
                by_cases hs18 : 0 ≤ (10 / 3 : ℝ) * b + (-5 / 3 : ℝ) * m + (-4 / 3 : ℝ)
                ·
                  by_cases hs19 : 0 ≤ (-10 / 3 : ℝ) * a + (-5 / 3 : ℝ) * m + (13 / 3 : ℝ)
                  ·
                    have hq0 : 0 ≤ (10 : ℝ) * a + (-10 : ℝ) * b + (0 : ℝ) := by first | assumption | linarith
                    have hq1 : 0 ≤ (-10 / 3 : ℝ) * a + (20 / 3 : ℝ) * b + (-7 / 3 : ℝ) := by first | assumption | linarith
                    have hq2 : 0 ≤ (-5 / 3 : ℝ) * a + (-5 / 3 : ℝ) * b + (5 / 2 : ℝ) * m + (5 / 6 : ℝ) := by first | assumption | linarith
                    have hq3 : 0 ≤ (-5 : ℝ) * a + (5 : ℝ) * b + (-5 / 2 : ℝ) * m + (5 / 2 : ℝ) := by first | assumption | linarith
                    exact tetra6 a b m hq0 hq1 hq2 hq3
                  ·
                    by_cases hs21 : 0 ≤ (10 / 3 : ℝ) * a + (-10 / 3 : ℝ) * b + (5 / 3 : ℝ) * m + (-5 / 3 : ℝ)
                    ·
                      have hq0 : 0 ≤ (-5 : ℝ) * m + (5 : ℝ) := by first | assumption | linarith
                      have hq1 : 0 ≤ (10 / 3 : ℝ) * b + (5 / 3 : ℝ) * m + (-4 : ℝ) := by first | assumption | linarith
                      have hq2 : 0 ≤ (-10 / 3 : ℝ) * a + (5 / 3 : ℝ) * m + (5 / 3 : ℝ) := by first | assumption | linarith
                      have hq3 : 0 ≤ (10 / 3 : ℝ) * a + (-10 / 3 : ℝ) * b + (5 / 3 : ℝ) * m + (-5 / 3 : ℝ) := by first | assumption | linarith
                      exact tetra5 a b m hq0 hq1 hq2 hq3
                    ·
                      have hq0 : 0 ≤ (10 : ℝ) * a + (-10 : ℝ) * b + (0 : ℝ) := by first | assumption | linarith
                      have hq1 : 0 ≤ (-10 / 3 : ℝ) * a + (20 / 3 : ℝ) * b + (-7 / 3 : ℝ) := by first | assumption | linarith
                      have hq2 : 0 ≤ (-5 / 3 : ℝ) * a + (-5 / 3 : ℝ) * b + (5 / 2 : ℝ) * m + (5 / 6 : ℝ) := by first | assumption | linarith
                      have hq3 : 0 ≤ (-5 : ℝ) * a + (5 : ℝ) * b + (-5 / 2 : ℝ) * m + (5 / 2 : ℝ) := by first | assumption | linarith
                      exact tetra6 a b m hq0 hq1 hq2 hq3
                ·
                  by_cases hs24 : 0 ≤ (10 / 3 : ℝ) * a + (-10 / 3 : ℝ) * b + (5 / 3 : ℝ) * m + (-5 / 3 : ℝ)
                  ·
                    have hq0 : 0 ≤ (-5 : ℝ) * m + (5 : ℝ) := by first | assumption | linarith
                    have hq1 : 0 ≤ (10 / 3 : ℝ) * b + (5 / 3 : ℝ) * m + (-4 : ℝ) := by first | assumption | linarith
                    have hq2 : 0 ≤ (-10 / 3 : ℝ) * a + (5 / 3 : ℝ) * m + (5 / 3 : ℝ) := by first | assumption | linarith
                    have hq3 : 0 ≤ (10 / 3 : ℝ) * a + (-10 / 3 : ℝ) * b + (5 / 3 : ℝ) * m + (-5 / 3 : ℝ) := by first | assumption | linarith
                    exact tetra5 a b m hq0 hq1 hq2 hq3
                  ·
                    have hq0 : 0 ≤ (10 : ℝ) * a + (-10 : ℝ) * b + (0 : ℝ) := by first | assumption | linarith
                    have hq1 : 0 ≤ (-10 / 3 : ℝ) * a + (20 / 3 : ℝ) * b + (-7 / 3 : ℝ) := by first | assumption | linarith
                    have hq2 : 0 ≤ (-5 / 3 : ℝ) * a + (-5 / 3 : ℝ) * b + (5 / 2 : ℝ) * m + (5 / 6 : ℝ) := by first | assumption | linarith
                    have hq3 : 0 ≤ (-5 : ℝ) * a + (5 : ℝ) * b + (-5 / 2 : ℝ) * m + (5 / 2 : ℝ) := by first | assumption | linarith
                    exact tetra6 a b m hq0 hq1 hq2 hq3
            ·
              by_cases hs27 : 0 ≤ (-10 / 3 : ℝ) * a + (-5 / 3 : ℝ) * m + (13 / 3 : ℝ)
              ·
                have hq0 : 0 ≤ (10 : ℝ) * a + (-10 : ℝ) * b + (0 : ℝ) := by first | assumption | linarith
                have hq1 : 0 ≤ (-10 / 3 : ℝ) * a + (20 / 3 : ℝ) * b + (-7 / 3 : ℝ) := by first | assumption | linarith
                have hq2 : 0 ≤ (-5 / 3 : ℝ) * a + (-5 / 3 : ℝ) * b + (5 / 2 : ℝ) * m + (5 / 6 : ℝ) := by first | assumption | linarith
                have hq3 : 0 ≤ (-5 : ℝ) * a + (5 : ℝ) * b + (-5 / 2 : ℝ) * m + (5 / 2 : ℝ) := by first | assumption | linarith
                exact tetra6 a b m hq0 hq1 hq2 hq3
              ·
                by_cases hs29 : 0 ≤ (10 / 3 : ℝ) * a + (-10 / 3 : ℝ) * b + (5 / 3 : ℝ) * m + (-5 / 3 : ℝ)
                ·
                  have hq0 : 0 ≤ (-5 : ℝ) * m + (5 : ℝ) := by first | assumption | linarith
                  have hq1 : 0 ≤ (10 / 3 : ℝ) * b + (5 / 3 : ℝ) * m + (-4 : ℝ) := by first | assumption | linarith
                  have hq2 : 0 ≤ (-10 / 3 : ℝ) * a + (5 / 3 : ℝ) * m + (5 / 3 : ℝ) := by first | assumption | linarith
                  have hq3 : 0 ≤ (10 / 3 : ℝ) * a + (-10 / 3 : ℝ) * b + (5 / 3 : ℝ) * m + (-5 / 3 : ℝ) := by first | assumption | linarith
                  exact tetra5 a b m hq0 hq1 hq2 hq3
                ·
                  have hq0 : 0 ≤ (10 : ℝ) * a + (-10 : ℝ) * b + (0 : ℝ) := by first | assumption | linarith
                  have hq1 : 0 ≤ (-10 / 3 : ℝ) * a + (20 / 3 : ℝ) * b + (-7 / 3 : ℝ) := by first | assumption | linarith
                  have hq2 : 0 ≤ (-5 / 3 : ℝ) * a + (-5 / 3 : ℝ) * b + (5 / 2 : ℝ) * m + (5 / 6 : ℝ) := by first | assumption | linarith
                  have hq3 : 0 ≤ (-5 : ℝ) * a + (5 : ℝ) * b + (-5 / 2 : ℝ) * m + (5 / 2 : ℝ) := by first | assumption | linarith
                  exact tetra6 a b m hq0 hq1 hq2 hq3
    ·
      by_cases hs32 : 0 ≤ (5 : ℝ) * a + (5 / 2 : ℝ) * m + (-13 / 2 : ℝ)
      ·
        by_cases hs33 : 0 ≤ (20 / 3 : ℝ) * a + (-10 / 3 : ℝ) * b + (-10 / 3 : ℝ)
        ·
          have hq0 : 0 ≤ (-10 : ℝ) * a + (10 : ℝ) := by first | assumption | linarith
          have hq1 : 0 ≤ (5 : ℝ) * a + (5 / 2 : ℝ) * m + (-13 / 2 : ℝ) := by first | assumption | linarith
          have hq2 : 0 ≤ (20 / 3 : ℝ) * a + (-10 / 3 : ℝ) * b + (-10 / 3 : ℝ) := by first | assumption | linarith
          have hq3 : 0 ≤ (-5 / 3 : ℝ) * a + (10 / 3 : ℝ) * b + (-5 / 2 : ℝ) * m + (5 / 6 : ℝ) := by first | assumption | linarith
          exact tetra1 a b m hq0 hq1 hq2 hq3
        ·
          by_cases hs35 : 0 ≤ (10 / 3 : ℝ) * a + (-20 / 3 : ℝ) * b + (7 / 3 : ℝ)
          ·
            have hq0 : 0 ≤ (10 : ℝ) * b + (-7 : ℝ) := by first | assumption | linarith
            have hq1 : 0 ≤ (10 / 3 : ℝ) * a + (-20 / 3 : ℝ) * b + (7 / 3 : ℝ) := by first | assumption | linarith
            have hq2 : 0 ≤ (-10 / 3 : ℝ) * a + (5 / 3 : ℝ) * b + (5 / 2 : ℝ) * m + (-1 / 3 : ℝ) := by first | assumption | linarith
            have hq3 : 0 ≤ (-5 : ℝ) * b + (-5 / 2 : ℝ) * m + (6 : ℝ) := by first | assumption | linarith
            exact tetra2 a b m hq0 hq1 hq2 hq3
          ·
            by_cases hs37 : 0 ≤ (-5 : ℝ) * b + (5 / 2 : ℝ) * m + (2 : ℝ)
            ·
              have hq0 : 0 ≤ (10 : ℝ) * a + (-10 : ℝ) * b + (0 : ℝ) := by first | assumption | linarith
              have hq1 : 0 ≤ (-10 / 3 : ℝ) * a + (20 / 3 : ℝ) * b + (-7 / 3 : ℝ) := by first | assumption | linarith
              have hq2 : 0 ≤ (-5 / 3 : ℝ) * a + (-5 / 3 : ℝ) * b + (5 / 2 : ℝ) * m + (5 / 6 : ℝ) := by first | assumption | linarith
              have hq3 : 0 ≤ (-5 : ℝ) * a + (5 : ℝ) * b + (-5 / 2 : ℝ) * m + (5 / 2 : ℝ) := by first | assumption | linarith
              exact tetra6 a b m hq0 hq1 hq2 hq3
            ·
              by_cases hs39 : 0 ≤ (-10 / 3 : ℝ) * a + (-5 / 3 : ℝ) * m + (13 / 3 : ℝ)
              ·
                by_cases hs40 : 0 ≤ (10 / 3 : ℝ) * a + (-10 / 3 : ℝ) * b + (-5 / 3 : ℝ) * m + (1 : ℝ)
                ·
                  have hq0 : 0 ≤ (5 : ℝ) * m + (-3 : ℝ) := by first | assumption | linarith
                  have hq1 : 0 ≤ (10 / 3 : ℝ) * b + (-5 / 3 : ℝ) * m + (-4 / 3 : ℝ) := by first | assumption | linarith
                  have hq2 : 0 ≤ (-10 / 3 : ℝ) * a + (-5 / 3 : ℝ) * m + (13 / 3 : ℝ) := by first | assumption | linarith
                  have hq3 : 0 ≤ (10 / 3 : ℝ) * a + (-10 / 3 : ℝ) * b + (-5 / 3 : ℝ) * m + (1 : ℝ) := by first | assumption | linarith
                  exact tetra4 a b m hq0 hq1 hq2 hq3
                ·
                  by_cases hs42 : 0 ≤ (-10 / 3 : ℝ) * a + (5 / 3 : ℝ) * m + (5 / 3 : ℝ)
                  ·
                    by_cases hs43 : 0 ≤ (10 / 3 : ℝ) * a + (-10 / 3 : ℝ) * b + (5 / 3 : ℝ) * m + (-5 / 3 : ℝ)
                    ·
                      have hq0 : 0 ≤ (-5 : ℝ) * m + (5 : ℝ) := by first | assumption | linarith
                      have hq1 : 0 ≤ (10 / 3 : ℝ) * b + (5 / 3 : ℝ) * m + (-4 : ℝ) := by first | assumption | linarith
                      have hq2 : 0 ≤ (-10 / 3 : ℝ) * a + (5 / 3 : ℝ) * m + (5 / 3 : ℝ) := by first | assumption | linarith
                      have hq3 : 0 ≤ (10 / 3 : ℝ) * a + (-10 / 3 : ℝ) * b + (5 / 3 : ℝ) * m + (-5 / 3 : ℝ) := by first | assumption | linarith
                      exact tetra5 a b m hq0 hq1 hq2 hq3
                    ·
                      by_cases hs45 : 0 ≤ (-5 / 3 : ℝ) * a + (-5 / 3 : ℝ) * b + (5 / 2 : ℝ) * m + (5 / 6 : ℝ)
                      ·
                        have hq0 : 0 ≤ (10 : ℝ) * a + (-10 : ℝ) * b + (0 : ℝ) := by first | assumption | linarith
                        have hq1 : 0 ≤ (-10 / 3 : ℝ) * a + (20 / 3 : ℝ) * b + (-7 / 3 : ℝ) := by first | assumption | linarith
                        have hq2 : 0 ≤ (-5 / 3 : ℝ) * a + (-5 / 3 : ℝ) * b + (5 / 2 : ℝ) * m + (5 / 6 : ℝ) := by first | assumption | linarith
                        have hq3 : 0 ≤ (-5 : ℝ) * a + (5 : ℝ) * b + (-5 / 2 : ℝ) * m + (5 / 2 : ℝ) := by first | assumption | linarith
                        exact tetra6 a b m hq0 hq1 hq2 hq3
                      ·
                        have hq0 : 0 ≤ (10 : ℝ) * a + (-10 : ℝ) * b + (0 : ℝ) := by first | assumption | linarith
                        have hq1 : 0 ≤ (-5 : ℝ) * a + (5 : ℝ) * b + (5 / 2 : ℝ) * m + (-3 / 2 : ℝ) := by first | assumption | linarith
                        have hq2 : 0 ≤ (-20 / 3 : ℝ) * a + (10 / 3 : ℝ) * b + (10 / 3 : ℝ) := by first | assumption | linarith
                        have hq3 : 0 ≤ (5 / 3 : ℝ) * a + (5 / 3 : ℝ) * b + (-5 / 2 : ℝ) * m + (-5 / 6 : ℝ) := by first | assumption | linarith
                        exact tetra7 a b m hq0 hq1 hq2 hq3
                  ·
                    have hq0 : 0 ≤ (10 : ℝ) * a + (-10 : ℝ) * b + (0 : ℝ) := by first | assumption | linarith
                    have hq1 : 0 ≤ (-5 : ℝ) * a + (5 : ℝ) * b + (5 / 2 : ℝ) * m + (-3 / 2 : ℝ) := by first | assumption | linarith
                    have hq2 : 0 ≤ (-20 / 3 : ℝ) * a + (10 / 3 : ℝ) * b + (10 / 3 : ℝ) := by first | assumption | linarith
                    have hq3 : 0 ≤ (5 / 3 : ℝ) * a + (5 / 3 : ℝ) * b + (-5 / 2 : ℝ) * m + (-5 / 6 : ℝ) := by first | assumption | linarith
                    exact tetra7 a b m hq0 hq1 hq2 hq3
              ·
                by_cases hs49 : 0 ≤ (-10 / 3 : ℝ) * a + (5 / 3 : ℝ) * m + (5 / 3 : ℝ)
                ·
                  by_cases hs50 : 0 ≤ (10 / 3 : ℝ) * a + (-10 / 3 : ℝ) * b + (5 / 3 : ℝ) * m + (-5 / 3 : ℝ)
                  ·
                    have hq0 : 0 ≤ (-5 : ℝ) * m + (5 : ℝ) := by first | assumption | linarith
                    have hq1 : 0 ≤ (10 / 3 : ℝ) * b + (5 / 3 : ℝ) * m + (-4 : ℝ) := by first | assumption | linarith
                    have hq2 : 0 ≤ (-10 / 3 : ℝ) * a + (5 / 3 : ℝ) * m + (5 / 3 : ℝ) := by first | assumption | linarith
                    have hq3 : 0 ≤ (10 / 3 : ℝ) * a + (-10 / 3 : ℝ) * b + (5 / 3 : ℝ) * m + (-5 / 3 : ℝ) := by first | assumption | linarith
                    exact tetra5 a b m hq0 hq1 hq2 hq3
                  ·
                    by_cases hs52 : 0 ≤ (-5 / 3 : ℝ) * a + (-5 / 3 : ℝ) * b + (5 / 2 : ℝ) * m + (5 / 6 : ℝ)
                    ·
                      have hq0 : 0 ≤ (10 : ℝ) * a + (-10 : ℝ) * b + (0 : ℝ) := by first | assumption | linarith
                      have hq1 : 0 ≤ (-10 / 3 : ℝ) * a + (20 / 3 : ℝ) * b + (-7 / 3 : ℝ) := by first | assumption | linarith
                      have hq2 : 0 ≤ (-5 / 3 : ℝ) * a + (-5 / 3 : ℝ) * b + (5 / 2 : ℝ) * m + (5 / 6 : ℝ) := by first | assumption | linarith
                      have hq3 : 0 ≤ (-5 : ℝ) * a + (5 : ℝ) * b + (-5 / 2 : ℝ) * m + (5 / 2 : ℝ) := by first | assumption | linarith
                      exact tetra6 a b m hq0 hq1 hq2 hq3
                    ·
                      have hq0 : 0 ≤ (10 : ℝ) * a + (-10 : ℝ) * b + (0 : ℝ) := by first | assumption | linarith
                      have hq1 : 0 ≤ (-5 : ℝ) * a + (5 : ℝ) * b + (5 / 2 : ℝ) * m + (-3 / 2 : ℝ) := by first | assumption | linarith
                      have hq2 : 0 ≤ (-20 / 3 : ℝ) * a + (10 / 3 : ℝ) * b + (10 / 3 : ℝ) := by first | assumption | linarith
                      have hq3 : 0 ≤ (5 / 3 : ℝ) * a + (5 / 3 : ℝ) * b + (-5 / 2 : ℝ) * m + (-5 / 6 : ℝ) := by first | assumption | linarith
                      exact tetra7 a b m hq0 hq1 hq2 hq3
                ·
                  have hq0 : 0 ≤ (10 : ℝ) * a + (-10 : ℝ) * b + (0 : ℝ) := by first | assumption | linarith
                  have hq1 : 0 ≤ (-5 : ℝ) * a + (5 : ℝ) * b + (5 / 2 : ℝ) * m + (-3 / 2 : ℝ) := by first | assumption | linarith
                  have hq2 : 0 ≤ (-20 / 3 : ℝ) * a + (10 / 3 : ℝ) * b + (10 / 3 : ℝ) := by first | assumption | linarith
                  have hq3 : 0 ≤ (5 / 3 : ℝ) * a + (5 / 3 : ℝ) * b + (-5 / 2 : ℝ) * m + (-5 / 6 : ℝ) := by first | assumption | linarith
                  exact tetra7 a b m hq0 hq1 hq2 hq3
      ·
        by_cases hs56 : 0 ≤ (10 / 3 : ℝ) * a + (-20 / 3 : ℝ) * b + (7 / 3 : ℝ)
        ·
          have hq0 : 0 ≤ (5 : ℝ) * m + (-3 : ℝ) := by first | assumption | linarith
          have hq1 : 0 ≤ (10 / 3 : ℝ) * b + (-5 / 3 : ℝ) * m + (-4 / 3 : ℝ) := by first | assumption | linarith
          have hq2 : 0 ≤ (-10 / 3 : ℝ) * a + (-5 / 3 : ℝ) * m + (13 / 3 : ℝ) := by first | assumption | linarith
          have hq3 : 0 ≤ (10 / 3 : ℝ) * a + (-10 / 3 : ℝ) * b + (-5 / 3 : ℝ) * m + (1 : ℝ) := by first | assumption | linarith
          exact tetra4 a b m hq0 hq1 hq2 hq3
        ·
          by_cases hs58 : 0 ≤ (-5 : ℝ) * b + (5 / 2 : ℝ) * m + (2 : ℝ)
          ·
            have hq0 : 0 ≤ (10 : ℝ) * a + (-10 : ℝ) * b + (0 : ℝ) := by first | assumption | linarith
            have hq1 : 0 ≤ (-10 / 3 : ℝ) * a + (20 / 3 : ℝ) * b + (-7 / 3 : ℝ) := by first | assumption | linarith
            have hq2 : 0 ≤ (-5 / 3 : ℝ) * a + (-5 / 3 : ℝ) * b + (5 / 2 : ℝ) * m + (5 / 6 : ℝ) := by first | assumption | linarith
            have hq3 : 0 ≤ (-5 : ℝ) * a + (5 : ℝ) * b + (-5 / 2 : ℝ) * m + (5 / 2 : ℝ) := by first | assumption | linarith
            exact tetra6 a b m hq0 hq1 hq2 hq3
          ·
            by_cases hs60 : 0 ≤ (10 / 3 : ℝ) * a + (-10 / 3 : ℝ) * b + (-5 / 3 : ℝ) * m + (1 : ℝ)
            ·
              have hq0 : 0 ≤ (5 : ℝ) * m + (-3 : ℝ) := by first | assumption | linarith
              have hq1 : 0 ≤ (10 / 3 : ℝ) * b + (-5 / 3 : ℝ) * m + (-4 / 3 : ℝ) := by first | assumption | linarith
              have hq2 : 0 ≤ (-10 / 3 : ℝ) * a + (-5 / 3 : ℝ) * m + (13 / 3 : ℝ) := by first | assumption | linarith
              have hq3 : 0 ≤ (10 / 3 : ℝ) * a + (-10 / 3 : ℝ) * b + (-5 / 3 : ℝ) * m + (1 : ℝ) := by first | assumption | linarith
              exact tetra4 a b m hq0 hq1 hq2 hq3
            ·
              by_cases hs62 : 0 ≤ (10 / 3 : ℝ) * b + (5 / 3 : ℝ) * m + (-4 : ℝ)
              ·
                by_cases hs63 : 0 ≤ (-10 / 3 : ℝ) * a + (5 / 3 : ℝ) * m + (5 / 3 : ℝ)
                ·
                  by_cases hs64 : 0 ≤ (10 / 3 : ℝ) * a + (-10 / 3 : ℝ) * b + (5 / 3 : ℝ) * m + (-5 / 3 : ℝ)
                  ·
                    have hq0 : 0 ≤ (-5 : ℝ) * m + (5 : ℝ) := by first | assumption | linarith
                    have hq1 : 0 ≤ (10 / 3 : ℝ) * b + (5 / 3 : ℝ) * m + (-4 : ℝ) := by first | assumption | linarith
                    have hq2 : 0 ≤ (-10 / 3 : ℝ) * a + (5 / 3 : ℝ) * m + (5 / 3 : ℝ) := by first | assumption | linarith
                    have hq3 : 0 ≤ (10 / 3 : ℝ) * a + (-10 / 3 : ℝ) * b + (5 / 3 : ℝ) * m + (-5 / 3 : ℝ) := by first | assumption | linarith
                    exact tetra5 a b m hq0 hq1 hq2 hq3
                  ·
                    by_cases hs66 : 0 ≤ (-5 / 3 : ℝ) * a + (-5 / 3 : ℝ) * b + (5 / 2 : ℝ) * m + (5 / 6 : ℝ)
                    ·
                      have hq0 : 0 ≤ (10 : ℝ) * a + (-10 : ℝ) * b + (0 : ℝ) := by first | assumption | linarith
                      have hq1 : 0 ≤ (-10 / 3 : ℝ) * a + (20 / 3 : ℝ) * b + (-7 / 3 : ℝ) := by first | assumption | linarith
                      have hq2 : 0 ≤ (-5 / 3 : ℝ) * a + (-5 / 3 : ℝ) * b + (5 / 2 : ℝ) * m + (5 / 6 : ℝ) := by first | assumption | linarith
                      have hq3 : 0 ≤ (-5 : ℝ) * a + (5 : ℝ) * b + (-5 / 2 : ℝ) * m + (5 / 2 : ℝ) := by first | assumption | linarith
                      exact tetra6 a b m hq0 hq1 hq2 hq3
                    ·
                      have hq0 : 0 ≤ (10 : ℝ) * a + (-10 : ℝ) * b + (0 : ℝ) := by first | assumption | linarith
                      have hq1 : 0 ≤ (-5 : ℝ) * a + (5 : ℝ) * b + (5 / 2 : ℝ) * m + (-3 / 2 : ℝ) := by first | assumption | linarith
                      have hq2 : 0 ≤ (-20 / 3 : ℝ) * a + (10 / 3 : ℝ) * b + (10 / 3 : ℝ) := by first | assumption | linarith
                      have hq3 : 0 ≤ (5 / 3 : ℝ) * a + (5 / 3 : ℝ) * b + (-5 / 2 : ℝ) * m + (-5 / 6 : ℝ) := by first | assumption | linarith
                      exact tetra7 a b m hq0 hq1 hq2 hq3
                ·
                  have hq0 : 0 ≤ (10 : ℝ) * a + (-10 : ℝ) * b + (0 : ℝ) := by first | assumption | linarith
                  have hq1 : 0 ≤ (-5 : ℝ) * a + (5 : ℝ) * b + (5 / 2 : ℝ) * m + (-3 / 2 : ℝ) := by first | assumption | linarith
                  have hq2 : 0 ≤ (-20 / 3 : ℝ) * a + (10 / 3 : ℝ) * b + (10 / 3 : ℝ) := by first | assumption | linarith
                  have hq3 : 0 ≤ (5 / 3 : ℝ) * a + (5 / 3 : ℝ) * b + (-5 / 2 : ℝ) * m + (-5 / 6 : ℝ) := by first | assumption | linarith
                  exact tetra7 a b m hq0 hq1 hq2 hq3
              ·
                have hq0 : 0 ≤ (10 : ℝ) * a + (-10 : ℝ) * b + (0 : ℝ) := by first | assumption | linarith
                have hq1 : 0 ≤ (-5 : ℝ) * a + (5 : ℝ) * b + (5 / 2 : ℝ) * m + (-3 / 2 : ℝ) := by first | assumption | linarith
                have hq2 : 0 ≤ (-20 / 3 : ℝ) * a + (10 / 3 : ℝ) * b + (10 / 3 : ℝ) := by first | assumption | linarith
                have hq3 : 0 ≤ (5 / 3 : ℝ) * a + (5 / 3 : ℝ) * b + (-5 / 2 : ℝ) * m + (-5 / 6 : ℝ) := by first | assumption | linarith
                exact tetra7 a b m hq0 hq1 hq2 hq3
  ·
    by_cases hs71 : 0 ≤ (5 : ℝ) * a + (5 / 2 : ℝ) * m + (-13 / 2 : ℝ)
    ·
      by_cases hs72 : 0 ≤ (20 / 3 : ℝ) * a + (-10 / 3 : ℝ) * b + (-10 / 3 : ℝ)
      ·
        by_cases hs73 : 0 ≤ (-5 / 3 : ℝ) * a + (10 / 3 : ℝ) * b + (-5 / 2 : ℝ) * m + (5 / 6 : ℝ)
        ·
          have hq0 : 0 ≤ (-10 : ℝ) * a + (10 : ℝ) := by first | assumption | linarith
          have hq1 : 0 ≤ (5 : ℝ) * a + (5 / 2 : ℝ) * m + (-13 / 2 : ℝ) := by first | assumption | linarith
          have hq2 : 0 ≤ (20 / 3 : ℝ) * a + (-10 / 3 : ℝ) * b + (-10 / 3 : ℝ) := by first | assumption | linarith
          have hq3 : 0 ≤ (-5 / 3 : ℝ) * a + (10 / 3 : ℝ) * b + (-5 / 2 : ℝ) * m + (5 / 6 : ℝ) := by first | assumption | linarith
          exact tetra1 a b m hq0 hq1 hq2 hq3
        ·
          by_cases hs75 : 0 ≤ (-10 / 3 : ℝ) * a + (5 / 3 : ℝ) * b + (5 / 2 : ℝ) * m + (-1 / 3 : ℝ)
          ·
            by_cases hs76 : 0 ≤ (-5 : ℝ) * b + (-5 / 2 : ℝ) * m + (6 : ℝ)
            ·
              have hq0 : 0 ≤ (10 : ℝ) * b + (-7 : ℝ) := by first | assumption | linarith
              have hq1 : 0 ≤ (10 / 3 : ℝ) * a + (-20 / 3 : ℝ) * b + (7 / 3 : ℝ) := by first | assumption | linarith
              have hq2 : 0 ≤ (-10 / 3 : ℝ) * a + (5 / 3 : ℝ) * b + (5 / 2 : ℝ) * m + (-1 / 3 : ℝ) := by first | assumption | linarith
              have hq3 : 0 ≤ (-5 : ℝ) * b + (-5 / 2 : ℝ) * m + (6 : ℝ) := by first | assumption | linarith
              exact tetra2 a b m hq0 hq1 hq2 hq3
            ·
              have hq0 : 0 ≤ (-5 : ℝ) * m + (5 : ℝ) := by first | assumption | linarith
              have hq1 : 0 ≤ (10 / 3 : ℝ) * b + (5 / 3 : ℝ) * m + (-4 : ℝ) := by first | assumption | linarith
              have hq2 : 0 ≤ (-10 / 3 : ℝ) * a + (5 / 3 : ℝ) * m + (5 / 3 : ℝ) := by first | assumption | linarith
              have hq3 : 0 ≤ (10 / 3 : ℝ) * a + (-10 / 3 : ℝ) * b + (5 / 3 : ℝ) * m + (-5 / 3 : ℝ) := by first | assumption | linarith
              exact tetra5 a b m hq0 hq1 hq2 hq3
          ·
            have hq0 : 0 ≤ (10 : ℝ) * b + (-7 : ℝ) := by first | assumption | linarith
            have hq1 : 0 ≤ (-5 : ℝ) * b + (5 / 2 : ℝ) * m + (2 : ℝ) := by first | assumption | linarith
            have hq2 : 0 ≤ (-10 / 3 : ℝ) * a + (-10 / 3 : ℝ) * b + (17 / 3 : ℝ) := by first | assumption | linarith
            have hq3 : 0 ≤ (10 / 3 : ℝ) * a + (-5 / 3 : ℝ) * b + (-5 / 2 : ℝ) * m + (1 / 3 : ℝ) := by first | assumption | linarith
            exact tetra3 a b m hq0 hq1 hq2 hq3
      ·
        by_cases hs80 : 0 ≤ (10 / 3 : ℝ) * a + (-20 / 3 : ℝ) * b + (7 / 3 : ℝ)
        ·
          by_cases hs81 : 0 ≤ (-5 : ℝ) * b + (-5 / 2 : ℝ) * m + (6 : ℝ)
          ·
            have hq0 : 0 ≤ (10 : ℝ) * b + (-7 : ℝ) := by first | assumption | linarith
            have hq1 : 0 ≤ (10 / 3 : ℝ) * a + (-20 / 3 : ℝ) * b + (7 / 3 : ℝ) := by first | assumption | linarith
            have hq2 : 0 ≤ (-10 / 3 : ℝ) * a + (5 / 3 : ℝ) * b + (5 / 2 : ℝ) * m + (-1 / 3 : ℝ) := by first | assumption | linarith
            have hq3 : 0 ≤ (-5 : ℝ) * b + (-5 / 2 : ℝ) * m + (6 : ℝ) := by first | assumption | linarith
            exact tetra2 a b m hq0 hq1 hq2 hq3
          ·
            have hq0 : 0 ≤ (-5 : ℝ) * m + (5 : ℝ) := by first | assumption | linarith
            have hq1 : 0 ≤ (10 / 3 : ℝ) * b + (5 / 3 : ℝ) * m + (-4 : ℝ) := by first | assumption | linarith
            have hq2 : 0 ≤ (-10 / 3 : ℝ) * a + (5 / 3 : ℝ) * m + (5 / 3 : ℝ) := by first | assumption | linarith
            have hq3 : 0 ≤ (10 / 3 : ℝ) * a + (-10 / 3 : ℝ) * b + (5 / 3 : ℝ) * m + (-5 / 3 : ℝ) := by first | assumption | linarith
            exact tetra5 a b m hq0 hq1 hq2 hq3
        ·
          by_cases hs84 : 0 ≤ (10 / 3 : ℝ) * a + (-5 / 3 : ℝ) * b + (-5 / 2 : ℝ) * m + (1 / 3 : ℝ)
          ·
            have hq0 : 0 ≤ (10 : ℝ) * b + (-7 : ℝ) := by first | assumption | linarith
            have hq1 : 0 ≤ (-5 : ℝ) * b + (5 / 2 : ℝ) * m + (2 : ℝ) := by first | assumption | linarith
            have hq2 : 0 ≤ (-10 / 3 : ℝ) * a + (-10 / 3 : ℝ) * b + (17 / 3 : ℝ) := by first | assumption | linarith
            have hq3 : 0 ≤ (10 / 3 : ℝ) * a + (-5 / 3 : ℝ) * b + (-5 / 2 : ℝ) * m + (1 / 3 : ℝ) := by first | assumption | linarith
            exact tetra3 a b m hq0 hq1 hq2 hq3
          ·
            by_cases hs86 : 0 ≤ (10 / 3 : ℝ) * b + (-5 / 3 : ℝ) * m + (-4 / 3 : ℝ)
            ·
              have hq0 : 0 ≤ (10 : ℝ) * a + (-10 : ℝ) * b + (0 : ℝ) := by first | assumption | linarith
              have hq1 : 0 ≤ (-10 / 3 : ℝ) * a + (20 / 3 : ℝ) * b + (-7 / 3 : ℝ) := by first | assumption | linarith
              have hq2 : 0 ≤ (-5 / 3 : ℝ) * a + (-5 / 3 : ℝ) * b + (5 / 2 : ℝ) * m + (5 / 6 : ℝ) := by first | assumption | linarith
              have hq3 : 0 ≤ (-5 : ℝ) * a + (5 : ℝ) * b + (-5 / 2 : ℝ) * m + (5 / 2 : ℝ) := by first | assumption | linarith
              exact tetra6 a b m hq0 hq1 hq2 hq3
            ·
              by_cases hs88 : 0 ≤ (10 / 3 : ℝ) * a + (-10 / 3 : ℝ) * b + (5 / 3 : ℝ) * m + (-5 / 3 : ℝ)
              ·
                have hq0 : 0 ≤ (-5 : ℝ) * m + (5 : ℝ) := by first | assumption | linarith
                have hq1 : 0 ≤ (10 / 3 : ℝ) * b + (5 / 3 : ℝ) * m + (-4 : ℝ) := by first | assumption | linarith
                have hq2 : 0 ≤ (-10 / 3 : ℝ) * a + (5 / 3 : ℝ) * m + (5 / 3 : ℝ) := by first | assumption | linarith
                have hq3 : 0 ≤ (10 / 3 : ℝ) * a + (-10 / 3 : ℝ) * b + (5 / 3 : ℝ) * m + (-5 / 3 : ℝ) := by first | assumption | linarith
                exact tetra5 a b m hq0 hq1 hq2 hq3
              ·
                have hq0 : 0 ≤ (10 : ℝ) * a + (-10 : ℝ) * b + (0 : ℝ) := by first | assumption | linarith
                have hq1 : 0 ≤ (-10 / 3 : ℝ) * a + (20 / 3 : ℝ) * b + (-7 / 3 : ℝ) := by first | assumption | linarith
                have hq2 : 0 ≤ (-5 / 3 : ℝ) * a + (-5 / 3 : ℝ) * b + (5 / 2 : ℝ) * m + (5 / 6 : ℝ) := by first | assumption | linarith
                have hq3 : 0 ≤ (-5 : ℝ) * a + (5 : ℝ) * b + (-5 / 2 : ℝ) * m + (5 / 2 : ℝ) := by first | assumption | linarith
                exact tetra6 a b m hq0 hq1 hq2 hq3
    ·
      by_cases hs91 : 0 ≤ (10 / 3 : ℝ) * a + (-20 / 3 : ℝ) * b + (7 / 3 : ℝ)
      ·
        by_cases hs92 : 0 ≤ (-10 / 3 : ℝ) * a + (5 / 3 : ℝ) * b + (5 / 2 : ℝ) * m + (-1 / 3 : ℝ)
        ·
          by_cases hs93 : 0 ≤ (-5 : ℝ) * b + (-5 / 2 : ℝ) * m + (6 : ℝ)
          ·
            have hq0 : 0 ≤ (10 : ℝ) * b + (-7 : ℝ) := by first | assumption | linarith
            have hq1 : 0 ≤ (10 / 3 : ℝ) * a + (-20 / 3 : ℝ) * b + (7 / 3 : ℝ) := by first | assumption | linarith
            have hq2 : 0 ≤ (-10 / 3 : ℝ) * a + (5 / 3 : ℝ) * b + (5 / 2 : ℝ) * m + (-1 / 3 : ℝ) := by first | assumption | linarith
            have hq3 : 0 ≤ (-5 : ℝ) * b + (-5 / 2 : ℝ) * m + (6 : ℝ) := by first | assumption | linarith
            exact tetra2 a b m hq0 hq1 hq2 hq3
          ·
            have hq0 : 0 ≤ (-5 : ℝ) * m + (5 : ℝ) := by first | assumption | linarith
            have hq1 : 0 ≤ (10 / 3 : ℝ) * b + (5 / 3 : ℝ) * m + (-4 : ℝ) := by first | assumption | linarith
            have hq2 : 0 ≤ (-10 / 3 : ℝ) * a + (5 / 3 : ℝ) * m + (5 / 3 : ℝ) := by first | assumption | linarith
            have hq3 : 0 ≤ (10 / 3 : ℝ) * a + (-10 / 3 : ℝ) * b + (5 / 3 : ℝ) * m + (-5 / 3 : ℝ) := by first | assumption | linarith
            exact tetra5 a b m hq0 hq1 hq2 hq3
        ·
          by_cases hs96 : 0 ≤ (-5 : ℝ) * b + (5 / 2 : ℝ) * m + (2 : ℝ)
          ·
            have hq0 : 0 ≤ (10 : ℝ) * b + (-7 : ℝ) := by first | assumption | linarith
            have hq1 : 0 ≤ (-5 : ℝ) * b + (5 / 2 : ℝ) * m + (2 : ℝ) := by first | assumption | linarith
            have hq2 : 0 ≤ (-10 / 3 : ℝ) * a + (-10 / 3 : ℝ) * b + (17 / 3 : ℝ) := by first | assumption | linarith
            have hq3 : 0 ≤ (10 / 3 : ℝ) * a + (-5 / 3 : ℝ) * b + (-5 / 2 : ℝ) * m + (1 / 3 : ℝ) := by first | assumption | linarith
            exact tetra3 a b m hq0 hq1 hq2 hq3
          ·
            have hq0 : 0 ≤ (5 : ℝ) * m + (-3 : ℝ) := by first | assumption | linarith
            have hq1 : 0 ≤ (10 / 3 : ℝ) * b + (-5 / 3 : ℝ) * m + (-4 / 3 : ℝ) := by first | assumption | linarith
            have hq2 : 0 ≤ (-10 / 3 : ℝ) * a + (-5 / 3 : ℝ) * m + (13 / 3 : ℝ) := by first | assumption | linarith
            have hq3 : 0 ≤ (10 / 3 : ℝ) * a + (-10 / 3 : ℝ) * b + (-5 / 3 : ℝ) * m + (1 : ℝ) := by first | assumption | linarith
            exact tetra4 a b m hq0 hq1 hq2 hq3
      ·
        by_cases hs99 : 0 ≤ (-5 : ℝ) * b + (5 / 2 : ℝ) * m + (2 : ℝ)
        ·
          by_cases hs100 : 0 ≤ (10 / 3 : ℝ) * a + (-5 / 3 : ℝ) * b + (-5 / 2 : ℝ) * m + (1 / 3 : ℝ)
          ·
            have hq0 : 0 ≤ (10 : ℝ) * b + (-7 : ℝ) := by first | assumption | linarith
            have hq1 : 0 ≤ (-5 : ℝ) * b + (5 / 2 : ℝ) * m + (2 : ℝ) := by first | assumption | linarith
            have hq2 : 0 ≤ (-10 / 3 : ℝ) * a + (-10 / 3 : ℝ) * b + (17 / 3 : ℝ) := by first | assumption | linarith
            have hq3 : 0 ≤ (10 / 3 : ℝ) * a + (-5 / 3 : ℝ) * b + (-5 / 2 : ℝ) * m + (1 / 3 : ℝ) := by first | assumption | linarith
            exact tetra3 a b m hq0 hq1 hq2 hq3
          ·
            by_cases hs102 : 0 ≤ (10 / 3 : ℝ) * b + (-5 / 3 : ℝ) * m + (-4 / 3 : ℝ)
            ·
              have hq0 : 0 ≤ (10 : ℝ) * a + (-10 : ℝ) * b + (0 : ℝ) := by first | assumption | linarith
              have hq1 : 0 ≤ (-10 / 3 : ℝ) * a + (20 / 3 : ℝ) * b + (-7 / 3 : ℝ) := by first | assumption | linarith
              have hq2 : 0 ≤ (-5 / 3 : ℝ) * a + (-5 / 3 : ℝ) * b + (5 / 2 : ℝ) * m + (5 / 6 : ℝ) := by first | assumption | linarith
              have hq3 : 0 ≤ (-5 : ℝ) * a + (5 : ℝ) * b + (-5 / 2 : ℝ) * m + (5 / 2 : ℝ) := by first | assumption | linarith
              exact tetra6 a b m hq0 hq1 hq2 hq3
            ·
              by_cases hs104 : 0 ≤ (10 / 3 : ℝ) * b + (5 / 3 : ℝ) * m + (-4 : ℝ)
              ·
                by_cases hs105 : 0 ≤ (10 / 3 : ℝ) * a + (-10 / 3 : ℝ) * b + (5 / 3 : ℝ) * m + (-5 / 3 : ℝ)
                ·
                  have hq0 : 0 ≤ (-5 : ℝ) * m + (5 : ℝ) := by first | assumption | linarith
                  have hq1 : 0 ≤ (10 / 3 : ℝ) * b + (5 / 3 : ℝ) * m + (-4 : ℝ) := by first | assumption | linarith
                  have hq2 : 0 ≤ (-10 / 3 : ℝ) * a + (5 / 3 : ℝ) * m + (5 / 3 : ℝ) := by first | assumption | linarith
                  have hq3 : 0 ≤ (10 / 3 : ℝ) * a + (-10 / 3 : ℝ) * b + (5 / 3 : ℝ) * m + (-5 / 3 : ℝ) := by first | assumption | linarith
                  exact tetra5 a b m hq0 hq1 hq2 hq3
                ·
                  have hq0 : 0 ≤ (10 : ℝ) * a + (-10 : ℝ) * b + (0 : ℝ) := by first | assumption | linarith
                  have hq1 : 0 ≤ (-10 / 3 : ℝ) * a + (20 / 3 : ℝ) * b + (-7 / 3 : ℝ) := by first | assumption | linarith
                  have hq2 : 0 ≤ (-5 / 3 : ℝ) * a + (-5 / 3 : ℝ) * b + (5 / 2 : ℝ) * m + (5 / 6 : ℝ) := by first | assumption | linarith
                  have hq3 : 0 ≤ (-5 : ℝ) * a + (5 : ℝ) * b + (-5 / 2 : ℝ) * m + (5 / 2 : ℝ) := by first | assumption | linarith
                  exact tetra6 a b m hq0 hq1 hq2 hq3
              ·
                have hq0 : 0 ≤ (10 : ℝ) * a + (-10 : ℝ) * b + (0 : ℝ) := by first | assumption | linarith
                have hq1 : 0 ≤ (-10 / 3 : ℝ) * a + (20 / 3 : ℝ) * b + (-7 / 3 : ℝ) := by first | assumption | linarith
                have hq2 : 0 ≤ (-5 / 3 : ℝ) * a + (-5 / 3 : ℝ) * b + (5 / 2 : ℝ) * m + (5 / 6 : ℝ) := by first | assumption | linarith
                have hq3 : 0 ≤ (-5 : ℝ) * a + (5 : ℝ) * b + (-5 / 2 : ℝ) * m + (5 / 2 : ℝ) := by first | assumption | linarith
                exact tetra6 a b m hq0 hq1 hq2 hq3
        ·
          by_cases hs109 : 0 ≤ (10 / 3 : ℝ) * a + (-10 / 3 : ℝ) * b + (-5 / 3 : ℝ) * m + (1 : ℝ)
          ·
            have hq0 : 0 ≤ (5 : ℝ) * m + (-3 : ℝ) := by first | assumption | linarith
            have hq1 : 0 ≤ (10 / 3 : ℝ) * b + (-5 / 3 : ℝ) * m + (-4 / 3 : ℝ) := by first | assumption | linarith
            have hq2 : 0 ≤ (-10 / 3 : ℝ) * a + (-5 / 3 : ℝ) * m + (13 / 3 : ℝ) := by first | assumption | linarith
            have hq3 : 0 ≤ (10 / 3 : ℝ) * a + (-10 / 3 : ℝ) * b + (-5 / 3 : ℝ) * m + (1 : ℝ) := by first | assumption | linarith
            exact tetra4 a b m hq0 hq1 hq2 hq3
          ·
            by_cases hs111 : 0 ≤ (10 / 3 : ℝ) * b + (5 / 3 : ℝ) * m + (-4 : ℝ)
            ·
              by_cases hs112 : 0 ≤ (10 / 3 : ℝ) * a + (-10 / 3 : ℝ) * b + (5 / 3 : ℝ) * m + (-5 / 3 : ℝ)
              ·
                have hq0 : 0 ≤ (-5 : ℝ) * m + (5 : ℝ) := by first | assumption | linarith
                have hq1 : 0 ≤ (10 / 3 : ℝ) * b + (5 / 3 : ℝ) * m + (-4 : ℝ) := by first | assumption | linarith
                have hq2 : 0 ≤ (-10 / 3 : ℝ) * a + (5 / 3 : ℝ) * m + (5 / 3 : ℝ) := by first | assumption | linarith
                have hq3 : 0 ≤ (10 / 3 : ℝ) * a + (-10 / 3 : ℝ) * b + (5 / 3 : ℝ) * m + (-5 / 3 : ℝ) := by first | assumption | linarith
                exact tetra5 a b m hq0 hq1 hq2 hq3
              ·
                by_cases hs114 : 0 ≤ (-5 / 3 : ℝ) * a + (-5 / 3 : ℝ) * b + (5 / 2 : ℝ) * m + (5 / 6 : ℝ)
                ·
                  have hq0 : 0 ≤ (10 : ℝ) * a + (-10 : ℝ) * b + (0 : ℝ) := by first | assumption | linarith
                  have hq1 : 0 ≤ (-10 / 3 : ℝ) * a + (20 / 3 : ℝ) * b + (-7 / 3 : ℝ) := by first | assumption | linarith
                  have hq2 : 0 ≤ (-5 / 3 : ℝ) * a + (-5 / 3 : ℝ) * b + (5 / 2 : ℝ) * m + (5 / 6 : ℝ) := by first | assumption | linarith
                  have hq3 : 0 ≤ (-5 : ℝ) * a + (5 : ℝ) * b + (-5 / 2 : ℝ) * m + (5 / 2 : ℝ) := by first | assumption | linarith
                  exact tetra6 a b m hq0 hq1 hq2 hq3
                ·
                  have hq0 : 0 ≤ (10 : ℝ) * a + (-10 : ℝ) * b + (0 : ℝ) := by first | assumption | linarith
                  have hq1 : 0 ≤ (-5 : ℝ) * a + (5 : ℝ) * b + (5 / 2 : ℝ) * m + (-3 / 2 : ℝ) := by first | assumption | linarith
                  have hq2 : 0 ≤ (-20 / 3 : ℝ) * a + (10 / 3 : ℝ) * b + (10 / 3 : ℝ) := by first | assumption | linarith
                  have hq3 : 0 ≤ (5 / 3 : ℝ) * a + (5 / 3 : ℝ) * b + (-5 / 2 : ℝ) * m + (-5 / 6 : ℝ) := by first | assumption | linarith
                  exact tetra7 a b m hq0 hq1 hq2 hq3
            ·
              by_cases hs117 : 0 ≤ (-5 / 3 : ℝ) * a + (-5 / 3 : ℝ) * b + (5 / 2 : ℝ) * m + (5 / 6 : ℝ)
              ·
                have hq0 : 0 ≤ (10 : ℝ) * a + (-10 : ℝ) * b + (0 : ℝ) := by first | assumption | linarith
                have hq1 : 0 ≤ (-10 / 3 : ℝ) * a + (20 / 3 : ℝ) * b + (-7 / 3 : ℝ) := by first | assumption | linarith
                have hq2 : 0 ≤ (-5 / 3 : ℝ) * a + (-5 / 3 : ℝ) * b + (5 / 2 : ℝ) * m + (5 / 6 : ℝ) := by first | assumption | linarith
                have hq3 : 0 ≤ (-5 : ℝ) * a + (5 : ℝ) * b + (-5 / 2 : ℝ) * m + (5 / 2 : ℝ) := by first | assumption | linarith
                exact tetra6 a b m hq0 hq1 hq2 hq3
              ·
                have hq0 : 0 ≤ (10 : ℝ) * a + (-10 : ℝ) * b + (0 : ℝ) := by first | assumption | linarith
                have hq1 : 0 ≤ (-5 : ℝ) * a + (5 : ℝ) * b + (5 / 2 : ℝ) * m + (-3 / 2 : ℝ) := by first | assumption | linarith
                have hq2 : 0 ≤ (-20 / 3 : ℝ) * a + (10 / 3 : ℝ) * b + (10 / 3 : ℝ) := by first | assumption | linarith
                have hq3 : 0 ≤ (5 / 3 : ℝ) * a + (5 / 3 : ℝ) * b + (-5 / 2 : ℝ) * m + (-5 / 6 : ℝ) := by first | assumption | linarith
                exact tetra7 a b m hq0 hq1 hq2 hq3
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainGeometryFinal.PeaksCell5
