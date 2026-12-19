-- Prove2me | solution 1 for HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainGeometryFinal.LowCell6.coverage
-- status  : ACCEPTED   (prove)
-- author  : @savarin
-- created : 2026-12-18T03:05:00.684974+00:00
-- url     : https://prove2.me/submissions/a28af265-fe37-435a-abca-67554620bcc0

import Definitions.hex_fb.hex_39.Def_HlawkaDiagonal_v1_Data_FinalSupport_AboveExponent_Checks_MainGeometryFinal_LowCell6Final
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

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainGeometryFinal.LowCell6

set_option maxHeartbeats 0 in
private theorem tetra0 (a b m : ℝ)
    (hq0 : 0 ≤ (25 / 2 : ℝ) * a + (-21 / 2 : ℝ))
    (hq1 : 0 ≤ (-25 / 4 : ℝ) * a + (25 / 6 : ℝ) * b + (13 / 4 : ℝ))
    (hq2 : 0 ≤ (-2375 / 1692 : ℝ) * a + (-25 / 6 : ℝ) * b + (1250 / 423 : ℝ) * m + (4771 / 1692 : ℝ))
    (hq3 : 0 ≤ (-2050 / 423 : ℝ) * a + (-1250 / 423 : ℝ) * m + (2297 / 423 : ℝ))
    : ∃ w : Fin 8 → ℝ, (∀ i, 0 ≤ w i) ∧ (∑ i, w i) = 1 ∧
      (∑ i, w i * vertices i 0) = a ∧ (∑ i, w i * vertices i 1) = b ∧
      (∑ i, w i * vertices i 2) = m := by
  simp only [vertices]
  refine ⟨![(-22225 / 6768 : ℝ) * a + (-1250 / 423 : ℝ) * m + (27869 / 6768 : ℝ), (1075 / 6768 : ℝ) * a + (-25 / 6 : ℝ) * b + (1250 / 423 : ℝ) * m + (10201 / 6768 : ℝ), (25 / 16 : ℝ) * a + (-21 / 16 : ℝ), (-75 / 16 : ℝ) * a + (25 / 6 : ℝ) * b + (31 / 16 : ℝ), (25 / 16 : ℝ) * a + (-21 / 16 : ℝ), (25 / 16 : ℝ) * a + (-21 / 16 : ℝ), (25 / 16 : ℝ) * a + (-21 / 16 : ℝ), (25 / 16 : ℝ) * a + (-21 / 16 : ℝ)], ?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i <;> simp only [Matrix.cons_val_zero', Matrix.cons_val_succ', Matrix.cons_val_fin_one] <;> linarith only [hq0, hq1, hq2, hq3]
  · norm_num [Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four, Matrix.head_cons, Matrix.tail_cons, Fin.sum_univ_succ, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] <;> ring
  · norm_num [Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four, Matrix.head_cons, Matrix.tail_cons, Fin.sum_univ_succ, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] <;> ring
  · norm_num [Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four, Matrix.head_cons, Matrix.tail_cons, Fin.sum_univ_succ, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] <;> ring
  · norm_num [Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four, Matrix.head_cons, Matrix.tail_cons, Fin.sum_univ_succ, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] <;> ring
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainGeometryFinal.LowCell6

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainGeometryFinal.LowCell6

set_option maxHeartbeats 0 in
private theorem tetra1 (a b m : ℝ)
    (hq0 : 0 ≤ (25 / 2 : ℝ) * a + (-21 / 2 : ℝ))
    (hq1 : 0 ≤ (-2525 / 309 : ℝ) * a + (-475 / 309 : ℝ) * b + (1250 / 309 : ℝ) * m + (2197 / 309 : ℝ))
    (hq2 : 0 ≤ (-25 / 4 : ℝ) * a + (-25 / 6 : ℝ) * b + (33 / 4 : ℝ))
    (hq3 : 0 ≤ (2375 / 1236 : ℝ) * a + (1175 / 206 : ℝ) * b + (-1250 / 309 : ℝ) * m + (-4771 / 1236 : ℝ))
    : ∃ w : Fin 8 → ℝ, (∀ i, 0 ≤ w i) ∧ (∑ i, w i) = 1 ∧
      (∑ i, w i * vertices i 0) = a ∧ (∑ i, w i * vertices i 1) = b ∧
      (∑ i, w i * vertices i 2) = m := by
  simp only [vertices]
  refine ⟨![(-75 / 16 : ℝ) * a + (-25 / 6 : ℝ) * b + (111 / 16 : ℝ), (25 / 16 : ℝ) * a + (-21 / 16 : ℝ), (17225 / 4944 : ℝ) * a + (1175 / 206 : ℝ) * b + (-1250 / 309 : ℝ) * m + (-25573 / 4944 : ℝ), (-32675 / 4944 : ℝ) * a + (-475 / 309 : ℝ) * b + (1250 / 309 : ℝ) * m + (28663 / 4944 : ℝ), (25 / 16 : ℝ) * a + (-21 / 16 : ℝ), (25 / 16 : ℝ) * a + (-21 / 16 : ℝ), (25 / 16 : ℝ) * a + (-21 / 16 : ℝ), (25 / 16 : ℝ) * a + (-21 / 16 : ℝ)], ?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i <;> simp only [Matrix.cons_val_zero', Matrix.cons_val_succ', Matrix.cons_val_fin_one] <;> linarith only [hq0, hq1, hq2, hq3]
  · norm_num [Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four, Matrix.head_cons, Matrix.tail_cons, Fin.sum_univ_succ, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] <;> ring
  · norm_num [Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four, Matrix.head_cons, Matrix.tail_cons, Fin.sum_univ_succ, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] <;> ring
  · norm_num [Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four, Matrix.head_cons, Matrix.tail_cons, Fin.sum_univ_succ, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] <;> ring
  · norm_num [Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four, Matrix.head_cons, Matrix.tail_cons, Fin.sum_univ_succ, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] <;> ring
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainGeometryFinal.LowCell6

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainGeometryFinal.LowCell6

set_option maxHeartbeats 0 in
private theorem tetra2 (a b m : ℝ)
    (hq0 : 0 ≤ (-25 / 2 : ℝ) * a + (25 / 2 : ℝ))
    (hq1 : 0 ≤ (25 / 4 : ℝ) * a + (25 / 6 : ℝ) * b + (-33 / 4 : ℝ))
    (hq2 : 0 ≤ (475 / 1388 : ℝ) * a + (-25 / 6 : ℝ) * b + (1250 / 347 : ℝ) * m + (1389 / 1388 : ℝ))
    (hq3 : 0 ≤ (2050 / 347 : ℝ) * a + (-1250 / 347 : ℝ) * m + (-1475 / 347 : ℝ))
    : ∃ w : Fin 8 → ℝ, (∀ i, 0 ≤ w i) ∧ (∑ i, w i) = 1 ∧
      (∑ i, w i * vertices i 0) = a ∧ (∑ i, w i * vertices i 1) = b ∧
      (∑ i, w i * vertices i 2) = m := by
  simp only [vertices]
  refine ⟨![(-25 / 16 : ℝ) * a + (25 / 16 : ℝ), (-25 / 16 : ℝ) * a + (25 / 16 : ℝ), (-25 / 16 : ℝ) * a + (25 / 16 : ℝ), (-25 / 16 : ℝ) * a + (25 / 16 : ℝ), (24125 / 5552 : ℝ) * a + (-1250 / 347 : ℝ) * m + (-14925 / 5552 : ℝ), (-6775 / 5552 : ℝ) * a + (-25 / 6 : ℝ) * b + (1250 / 347 : ℝ) * m + (14231 / 5552 : ℝ), (-25 / 16 : ℝ) * a + (25 / 16 : ℝ), (75 / 16 : ℝ) * a + (25 / 6 : ℝ) * b + (-107 / 16 : ℝ)], ?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i <;> simp only [Matrix.cons_val_zero', Matrix.cons_val_succ', Matrix.cons_val_fin_one] <;> linarith only [hq0, hq1, hq2, hq3]
  · norm_num [Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four, Matrix.head_cons, Matrix.tail_cons, Fin.sum_univ_succ, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] <;> ring
  · norm_num [Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four, Matrix.head_cons, Matrix.tail_cons, Fin.sum_univ_succ, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] <;> ring
  · norm_num [Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four, Matrix.head_cons, Matrix.tail_cons, Fin.sum_univ_succ, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] <;> ring
  · norm_num [Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four, Matrix.head_cons, Matrix.tail_cons, Fin.sum_univ_succ, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] <;> ring
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainGeometryFinal.LowCell6

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainGeometryFinal.LowCell6

set_option maxHeartbeats 0 in
private theorem tetra3 (a b m : ℝ)
    (hq0 : 0 ≤ (-25 / 2 : ℝ) * a + (25 / 2 : ℝ))
    (hq1 : 0 ≤ (1575 / 233 : ℝ) * a + (-475 / 233 : ℝ) * b + (1250 / 233 : ℝ) * m + (-1575 / 233 : ℝ))
    (hq2 : 0 ≤ (25 / 4 : ℝ) * a + (-25 / 6 : ℝ) * b + (-13 / 4 : ℝ))
    (hq3 : 0 ≤ (-475 / 932 : ℝ) * a + (8675 / 1398 : ℝ) * b + (-1250 / 233 : ℝ) * m + (-1389 / 932 : ℝ))
    : ∃ w : Fin 8 → ℝ, (∀ i, 0 ≤ w i) ∧ (∑ i, w i) = 1 ∧
      (∑ i, w i * vertices i 0) = a ∧ (∑ i, w i * vertices i 1) = b ∧
      (∑ i, w i * vertices i 2) = m := by
  simp only [vertices]
  refine ⟨![(-25 / 16 : ℝ) * a + (25 / 16 : ℝ), (-25 / 16 : ℝ) * a + (25 / 16 : ℝ), (-25 / 16 : ℝ) * a + (25 / 16 : ℝ), (-25 / 16 : ℝ) * a + (25 / 16 : ℝ), (75 / 16 : ℝ) * a + (-25 / 6 : ℝ) * b + (-27 / 16 : ℝ), (-25 / 16 : ℝ) * a + (25 / 16 : ℝ), (-7725 / 3728 : ℝ) * a + (8675 / 1398 : ℝ) * b + (-1250 / 233 : ℝ) * m + (269 / 3728 : ℝ), (19375 / 3728 : ℝ) * a + (-475 / 233 : ℝ) * b + (1250 / 233 : ℝ) * m + (-19375 / 3728 : ℝ)], ?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i <;> simp only [Matrix.cons_val_zero', Matrix.cons_val_succ', Matrix.cons_val_fin_one] <;> linarith only [hq0, hq1, hq2, hq3]
  · norm_num [Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four, Matrix.head_cons, Matrix.tail_cons, Fin.sum_univ_succ, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] <;> ring
  · norm_num [Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four, Matrix.head_cons, Matrix.tail_cons, Fin.sum_univ_succ, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] <;> ring
  · norm_num [Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four, Matrix.head_cons, Matrix.tail_cons, Fin.sum_univ_succ, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] <;> ring
  · norm_num [Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four, Matrix.head_cons, Matrix.tail_cons, Fin.sum_univ_succ, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] <;> ring
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainGeometryFinal.LowCell6

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainGeometryFinal.LowCell6

set_option maxHeartbeats 0 in
private theorem tetra4 (a b m : ℝ)
    (hq0 : 0 ≤ (25 / 3 : ℝ) * b + (-4 : ℝ))
    (hq1 : 0 ≤ (25 / 4 : ℝ) * a + (-25 / 6 : ℝ) * b + (-13 / 4 : ℝ))
    (hq2 : 0 ≤ (-25 / 4 : ℝ) * a + (-2375 / 2538 : ℝ) * b + (1250 / 423 : ℝ) * m + (9035 / 1692 : ℝ))
    (hq3 : 0 ≤ (-4100 / 1269 : ℝ) * b + (-1250 / 423 : ℝ) * m + (1231 / 423 : ℝ))
    : ∃ w : Fin 8 → ℝ, (∀ i, 0 ≤ w i) ∧ (∑ i, w i) = 1 ∧
      (∑ i, w i * vertices i 0) = a ∧ (∑ i, w i * vertices i 1) = b ∧
      (∑ i, w i * vertices i 2) = m := by
  simp only [vertices]
  refine ⟨![(-22225 / 10152 : ℝ) * b + (-1250 / 423 : ℝ) * m + (2039 / 846 : ℝ), (-25 / 4 : ℝ) * a + (1075 / 10152 : ℝ) * b + (1250 / 423 : ℝ) * m + (8189 / 1692 : ℝ), (25 / 24 : ℝ) * b + (-1 / 2 : ℝ), (25 / 24 : ℝ) * b + (-1 / 2 : ℝ), (25 / 24 : ℝ) * b + (-1 / 2 : ℝ), (25 / 4 : ℝ) * a + (-25 / 8 : ℝ) * b + (-15 / 4 : ℝ), (25 / 24 : ℝ) * b + (-1 / 2 : ℝ), (25 / 24 : ℝ) * b + (-1 / 2 : ℝ)], ?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i <;> simp only [Matrix.cons_val_zero', Matrix.cons_val_succ', Matrix.cons_val_fin_one] <;> linarith only [hq0, hq1, hq2, hq3]
  · norm_num [Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four, Matrix.head_cons, Matrix.tail_cons, Fin.sum_univ_succ, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] <;> ring
  · norm_num [Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four, Matrix.head_cons, Matrix.tail_cons, Fin.sum_univ_succ, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] <;> ring
  · norm_num [Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four, Matrix.head_cons, Matrix.tail_cons, Fin.sum_univ_succ, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] <;> ring
  · norm_num [Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four, Matrix.head_cons, Matrix.tail_cons, Fin.sum_univ_succ, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] <;> ring
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainGeometryFinal.LowCell6

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainGeometryFinal.LowCell6

set_option maxHeartbeats 0 in
private theorem tetra5 (a b m : ℝ)
    (hq0 : 0 ≤ (25 / 3 : ℝ) * b + (-4 : ℝ))
    (hq1 : 0 ≤ (-475 / 347 : ℝ) * a + (-5525 / 1041 : ℝ) * b + (1250 / 347 : ℝ) * m + (1131 / 347 : ℝ))
    (hq2 : 0 ≤ (-25 / 4 : ℝ) * a + (-25 / 6 : ℝ) * b + (33 / 4 : ℝ))
    (hq3 : 0 ≤ (10575 / 1388 : ℝ) * a + (2375 / 2082 : ℝ) * b + (-1250 / 347 : ℝ) * m + (-9035 / 1388 : ℝ))
    : ∃ w : Fin 8 → ℝ, (∀ i, 0 ≤ w i) ∧ (∑ i, w i) = 1 ∧
      (∑ i, w i * vertices i 0) = a ∧ (∑ i, w i * vertices i 1) = b ∧
      (∑ i, w i * vertices i 2) = m := by
  simp only [vertices]
  refine ⟨![(-25 / 4 : ℝ) * a + (-25 / 8 : ℝ) * b + (31 / 4 : ℝ), (25 / 24 : ℝ) * b + (-1 / 2 : ℝ), (25 / 24 : ℝ) * b + (-1 / 2 : ℝ), (25 / 24 : ℝ) * b + (-1 / 2 : ℝ), (10575 / 1388 : ℝ) * a + (18175 / 8328 : ℝ) * b + (-1250 / 347 : ℝ) * m + (-9729 / 1388 : ℝ), (-475 / 347 : ℝ) * a + (-35525 / 8328 : ℝ) * b + (1250 / 347 : ℝ) * m + (1915 / 694 : ℝ), (25 / 24 : ℝ) * b + (-1 / 2 : ℝ), (25 / 24 : ℝ) * b + (-1 / 2 : ℝ)], ?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i <;> simp only [Matrix.cons_val_zero', Matrix.cons_val_succ', Matrix.cons_val_fin_one] <;> linarith only [hq0, hq1, hq2, hq3]
  · norm_num [Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four, Matrix.head_cons, Matrix.tail_cons, Fin.sum_univ_succ, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] <;> ring
  · norm_num [Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four, Matrix.head_cons, Matrix.tail_cons, Fin.sum_univ_succ, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] <;> ring
  · norm_num [Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four, Matrix.head_cons, Matrix.tail_cons, Fin.sum_univ_succ, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] <;> ring
  · norm_num [Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four, Matrix.head_cons, Matrix.tail_cons, Fin.sum_univ_succ, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] <;> ring
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainGeometryFinal.LowCell6

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainGeometryFinal.LowCell6

set_option maxHeartbeats 0 in
private theorem tetra6 (a b m : ℝ)
    (hq0 : 0 ≤ (-25 / 3 : ℝ) * b + (6 : ℝ))
    (hq1 : 0 ≤ (25 / 4 : ℝ) * a + (25 / 6 : ℝ) * b + (-33 / 4 : ℝ))
    (hq2 : 0 ≤ (-25 / 4 : ℝ) * a + (-475 / 1854 : ℝ) * b + (1250 / 309 : ℝ) * m + (5653 / 1236 : ℝ))
    (hq3 : 0 ≤ (4100 / 927 : ℝ) * b + (-1250 / 309 : ℝ) * m + (-409 / 309 : ℝ))
    : ∃ w : Fin 8 → ℝ, (∀ i, 0 ≤ w i) ∧ (∑ i, w i) = 1 ∧
      (∑ i, w i * vertices i 0) = a ∧ (∑ i, w i * vertices i 1) = b ∧
      (∑ i, w i * vertices i 2) = m := by
  simp only [vertices]
  refine ⟨![(-25 / 24 : ℝ) * b + (3 / 4 : ℝ), (-25 / 24 : ℝ) * b + (3 / 4 : ℝ), (25075 / 7416 : ℝ) * b + (-1250 / 309 : ℝ) * m + (-709 / 1236 : ℝ), (-25 / 4 : ℝ) * a + (-9625 / 7416 : ℝ) * b + (1250 / 309 : ℝ) * m + (1645 / 309 : ℝ), (-25 / 24 : ℝ) * b + (3 / 4 : ℝ), (-25 / 24 : ℝ) * b + (3 / 4 : ℝ), (-25 / 24 : ℝ) * b + (3 / 4 : ℝ), (25 / 4 : ℝ) * a + (25 / 8 : ℝ) * b + (-15 / 2 : ℝ)], ?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i <;> simp only [Matrix.cons_val_zero', Matrix.cons_val_succ', Matrix.cons_val_fin_one] <;> linarith only [hq0, hq1, hq2, hq3]
  · norm_num [Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four, Matrix.head_cons, Matrix.tail_cons, Fin.sum_univ_succ, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] <;> ring
  · norm_num [Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four, Matrix.head_cons, Matrix.tail_cons, Fin.sum_univ_succ, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] <;> ring
  · norm_num [Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four, Matrix.head_cons, Matrix.tail_cons, Fin.sum_univ_succ, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] <;> ring
  · norm_num [Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four, Matrix.head_cons, Matrix.tail_cons, Fin.sum_univ_succ, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] <;> ring
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainGeometryFinal.LowCell6

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainGeometryFinal.LowCell6

set_option maxHeartbeats 0 in
private theorem tetra7 (a b m : ℝ)
    (hq0 : 0 ≤ (-25 / 3 : ℝ) * b + (6 : ℝ))
    (hq1 : 0 ≤ (-475 / 233 : ℝ) * a + (2675 / 699 : ℝ) * b + (1250 / 233 : ℝ) * m + (-509 / 233 : ℝ))
    (hq2 : 0 ≤ (-25 / 4 : ℝ) * a + (25 / 6 : ℝ) * b + (13 / 4 : ℝ))
    (hq3 : 0 ≤ (7725 / 932 : ℝ) * a + (475 / 1398 : ℝ) * b + (-1250 / 233 : ℝ) * m + (-5653 / 932 : ℝ))
    : ∃ w : Fin 8 → ℝ, (∀ i, 0 ≤ w i) ∧ (∑ i, w i) = 1 ∧
      (∑ i, w i * vertices i 0) = a ∧ (∑ i, w i * vertices i 1) = b ∧
      (∑ i, w i * vertices i 2) = m := by
  simp only [vertices]
  refine ⟨![(-25 / 24 : ℝ) * b + (3 / 4 : ℝ), (-25 / 24 : ℝ) * b + (3 / 4 : ℝ), (-25 / 4 : ℝ) * a + (25 / 8 : ℝ) * b + (4 : ℝ), (-25 / 24 : ℝ) * b + (3 / 4 : ℝ), (-25 / 24 : ℝ) * b + (3 / 4 : ℝ), (-25 / 24 : ℝ) * b + (3 / 4 : ℝ), (7725 / 932 : ℝ) * a + (-3925 / 5592 : ℝ) * b + (-1250 / 233 : ℝ) * m + (-2477 / 466 : ℝ), (-475 / 233 : ℝ) * a + (15575 / 5592 : ℝ) * b + (1250 / 233 : ℝ) * m + (-1337 / 932 : ℝ)], ?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i <;> simp only [Matrix.cons_val_zero', Matrix.cons_val_succ', Matrix.cons_val_fin_one] <;> linarith only [hq0, hq1, hq2, hq3]
  · norm_num [Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four, Matrix.head_cons, Matrix.tail_cons, Fin.sum_univ_succ, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] <;> ring
  · norm_num [Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four, Matrix.head_cons, Matrix.tail_cons, Fin.sum_univ_succ, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] <;> ring
  · norm_num [Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four, Matrix.head_cons, Matrix.tail_cons, Fin.sum_univ_succ, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] <;> ring
  · norm_num [Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four, Matrix.head_cons, Matrix.tail_cons, Fin.sum_univ_succ, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] <;> ring
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainGeometryFinal.LowCell6

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainGeometryFinal.LowCell6

set_option maxHeartbeats 0 in
private theorem tetra8 (a b m : ℝ)
    (hq0 : 0 ≤ (-625 / 82 : ℝ) * m + (575 / 164 : ℝ))
    (hq1 : 0 ≤ (25 / 4 : ℝ) * a + (625 / 164 : ℝ) * m + (-2297 / 328 : ℝ))
    (hq2 : 0 ≤ (-25 / 4 : ℝ) * a + (25 / 6 : ℝ) * b + (13 / 4 : ℝ))
    (hq3 : 0 ≤ (-25 / 6 : ℝ) * b + (625 / 164 : ℝ) * m + (409 / 328 : ℝ))
    : ∃ w : Fin 8 → ℝ, (∀ i, 0 ≤ w i) ∧ (∑ i, w i) = 1 ∧
      (∑ i, w i * vertices i 0) = a ∧ (∑ i, w i * vertices i 1) = b ∧
      (∑ i, w i * vertices i 2) = m := by
  simp only [vertices]
  refine ⟨![(-625 / 656 : ℝ) * m + (575 / 1312 : ℝ), (-25 / 6 : ℝ) * b + (1875 / 656 : ℝ) * m + (2211 / 1312 : ℝ), (-625 / 656 : ℝ) * m + (575 / 1312 : ℝ), (-25 / 4 : ℝ) * a + (25 / 6 : ℝ) * b + (-625 / 656 : ℝ) * m + (4839 / 1312 : ℝ), (-625 / 656 : ℝ) * m + (575 / 1312 : ℝ), (-625 / 656 : ℝ) * m + (575 / 1312 : ℝ), (-625 / 656 : ℝ) * m + (575 / 1312 : ℝ), (25 / 4 : ℝ) * a + (1875 / 656 : ℝ) * m + (-8613 / 1312 : ℝ)], ?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i <;> simp only [Matrix.cons_val_zero', Matrix.cons_val_succ', Matrix.cons_val_fin_one] <;> linarith only [hq0, hq1, hq2, hq3]
  · norm_num [Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four, Matrix.head_cons, Matrix.tail_cons, Fin.sum_univ_succ, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] <;> ring
  · norm_num [Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four, Matrix.head_cons, Matrix.tail_cons, Fin.sum_univ_succ, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] <;> ring
  · norm_num [Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four, Matrix.head_cons, Matrix.tail_cons, Fin.sum_univ_succ, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] <;> ring
  · norm_num [Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four, Matrix.head_cons, Matrix.tail_cons, Fin.sum_univ_succ, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] <;> ring
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainGeometryFinal.LowCell6

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainGeometryFinal.LowCell6

set_option maxHeartbeats 0 in
private theorem tetra9 (a b m : ℝ)
    (hq0 : 0 ≤ (-625 / 82 : ℝ) * m + (575 / 164 : ℝ))
    (hq1 : 0 ≤ (25 / 6 : ℝ) * b + (625 / 164 : ℝ) * m + (-1231 / 328 : ℝ))
    (hq2 : 0 ≤ (-25 / 4 : ℝ) * a + (625 / 164 : ℝ) * m + (1475 / 328 : ℝ))
    (hq3 : 0 ≤ (25 / 4 : ℝ) * a + (-25 / 6 : ℝ) * b + (-13 / 4 : ℝ))
    : ∃ w : Fin 8 → ℝ, (∀ i, 0 ≤ w i) ∧ (∑ i, w i) = 1 ∧
      (∑ i, w i * vertices i 0) = a ∧ (∑ i, w i * vertices i 1) = b ∧
      (∑ i, w i * vertices i 2) = m := by
  simp only [vertices]
  refine ⟨![(-625 / 656 : ℝ) * m + (575 / 1312 : ℝ), (-25 / 4 : ℝ) * a + (1875 / 656 : ℝ) * m + (6475 / 1312 : ℝ), (-625 / 656 : ℝ) * m + (575 / 1312 : ℝ), (-625 / 656 : ℝ) * m + (575 / 1312 : ℝ), (-625 / 656 : ℝ) * m + (575 / 1312 : ℝ), (25 / 4 : ℝ) * a + (-25 / 6 : ℝ) * b + (-625 / 656 : ℝ) * m + (-3689 / 1312 : ℝ), (-625 / 656 : ℝ) * m + (575 / 1312 : ℝ), (25 / 6 : ℝ) * b + (1875 / 656 : ℝ) * m + (-4349 / 1312 : ℝ)], ?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i <;> simp only [Matrix.cons_val_zero', Matrix.cons_val_succ', Matrix.cons_val_fin_one] <;> linarith only [hq0, hq1, hq2, hq3]
  · norm_num [Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four, Matrix.head_cons, Matrix.tail_cons, Fin.sum_univ_succ, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] <;> ring
  · norm_num [Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four, Matrix.head_cons, Matrix.tail_cons, Fin.sum_univ_succ, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] <;> ring
  · norm_num [Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four, Matrix.head_cons, Matrix.tail_cons, Fin.sum_univ_succ, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] <;> ring
  · norm_num [Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four, Matrix.head_cons, Matrix.tail_cons, Fin.sum_univ_succ, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] <;> ring
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainGeometryFinal.LowCell6

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainGeometryFinal.LowCell6

set_option maxHeartbeats 0 in
private theorem tetra10 (a b m : ℝ)
    (hq0 : 0 ≤ (-475 / 164 : ℝ) * a + (-475 / 164 : ℝ) * b + (625 / 82 : ℝ) * m + (475 / 164 : ℝ))
    (hq1 : 0 ≤ (-1575 / 328 : ℝ) * a + (475 / 328 : ℝ) * b + (-625 / 164 : ℝ) * m + (1575 / 328 : ℝ))
    (hq2 : 0 ≤ (25 / 4 : ℝ) * a + (25 / 6 : ℝ) * b + (-33 / 4 : ℝ))
    (hq3 : 0 ≤ (475 / 328 : ℝ) * a + (-2675 / 984 : ℝ) * b + (-625 / 164 : ℝ) * m + (509 / 328 : ℝ))
    : ∃ w : Fin 8 → ℝ, (∀ i, 0 ≤ w i) ∧ (∑ i, w i) = 1 ∧
      (∑ i, w i * vertices i 0) = a ∧ (∑ i, w i * vertices i 1) = b ∧
      (∑ i, w i * vertices i 2) = m := by
  simp only [vertices]
  refine ⟨![(-475 / 1312 : ℝ) * a + (-475 / 1312 : ℝ) * b + (625 / 656 : ℝ) * m + (475 / 1312 : ℝ), (-475 / 1312 : ℝ) * a + (-475 / 1312 : ℝ) * b + (625 / 656 : ℝ) * m + (475 / 1312 : ℝ), (-6775 / 1312 : ℝ) * a + (1425 / 1312 : ℝ) * b + (-1875 / 656 : ℝ) * m + (6775 / 1312 : ℝ), (-475 / 1312 : ℝ) * a + (-475 / 1312 : ℝ) * b + (625 / 656 : ℝ) * m + (475 / 1312 : ℝ), (1425 / 1312 : ℝ) * a + (-12125 / 3936 : ℝ) * b + (-1875 / 656 : ℝ) * m + (2511 / 1312 : ℝ), (-475 / 1312 : ℝ) * a + (-475 / 1312 : ℝ) * b + (625 / 656 : ℝ) * m + (475 / 1312 : ℝ), (7725 / 1312 : ℝ) * a + (14975 / 3936 : ℝ) * b + (625 / 656 : ℝ) * m + (-10349 / 1312 : ℝ), (-475 / 1312 : ℝ) * a + (-475 / 1312 : ℝ) * b + (625 / 656 : ℝ) * m + (475 / 1312 : ℝ)], ?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i <;> simp only [Matrix.cons_val_zero', Matrix.cons_val_succ', Matrix.cons_val_fin_one] <;> linarith only [hq0, hq1, hq2, hq3]
  · norm_num [Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four, Matrix.head_cons, Matrix.tail_cons, Fin.sum_univ_succ, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] <;> ring
  · norm_num [Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four, Matrix.head_cons, Matrix.tail_cons, Fin.sum_univ_succ, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] <;> ring
  · norm_num [Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four, Matrix.head_cons, Matrix.tail_cons, Fin.sum_univ_succ, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] <;> ring
  · norm_num [Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four, Matrix.head_cons, Matrix.tail_cons, Fin.sum_univ_succ, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] <;> ring
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainGeometryFinal.LowCell6

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainGeometryFinal.LowCell6

set_option maxHeartbeats 0 in
private theorem tetra11 (a b m : ℝ)
    (hq0 : 0 ≤ (-475 / 164 : ℝ) * a + (-475 / 164 : ℝ) * b + (625 / 82 : ℝ) * m + (475 / 164 : ℝ))
    (hq1 : 0 ≤ (475 / 328 : ℝ) * a + (5525 / 984 : ℝ) * b + (-625 / 164 : ℝ) * m + (-1131 / 328 : ℝ))
    (hq2 : 0 ≤ (2525 / 328 : ℝ) * a + (475 / 328 : ℝ) * b + (-625 / 164 : ℝ) * m + (-2197 / 328 : ℝ))
    (hq3 : 0 ≤ (-25 / 4 : ℝ) * a + (-25 / 6 : ℝ) * b + (33 / 4 : ℝ))
    : ∃ w : Fin 8 → ℝ, (∀ i, 0 ≤ w i) ∧ (∑ i, w i) = 1 ∧
      (∑ i, w i * vertices i 0) = a ∧ (∑ i, w i * vertices i 1) = b ∧
      (∑ i, w i * vertices i 2) = m := by
  simp only [vertices]
  refine ⟨![(-8675 / 1312 : ℝ) * a + (-17825 / 3936 : ℝ) * b + (625 / 656 : ℝ) * m + (11299 / 1312 : ℝ), (-475 / 1312 : ℝ) * a + (-475 / 1312 : ℝ) * b + (625 / 656 : ℝ) * m + (475 / 1312 : ℝ), (1425 / 1312 : ℝ) * a + (20675 / 3936 : ℝ) * b + (-1875 / 656 : ℝ) * m + (-4049 / 1312 : ℝ), (-475 / 1312 : ℝ) * a + (-475 / 1312 : ℝ) * b + (625 / 656 : ℝ) * m + (475 / 1312 : ℝ), (9625 / 1312 : ℝ) * a + (1425 / 1312 : ℝ) * b + (-1875 / 656 : ℝ) * m + (-8313 / 1312 : ℝ), (-475 / 1312 : ℝ) * a + (-475 / 1312 : ℝ) * b + (625 / 656 : ℝ) * m + (475 / 1312 : ℝ), (-475 / 1312 : ℝ) * a + (-475 / 1312 : ℝ) * b + (625 / 656 : ℝ) * m + (475 / 1312 : ℝ), (-475 / 1312 : ℝ) * a + (-475 / 1312 : ℝ) * b + (625 / 656 : ℝ) * m + (475 / 1312 : ℝ)], ?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i <;> simp only [Matrix.cons_val_zero', Matrix.cons_val_succ', Matrix.cons_val_fin_one] <;> linarith only [hq0, hq1, hq2, hq3]
  · norm_num [Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four, Matrix.head_cons, Matrix.tail_cons, Fin.sum_univ_succ, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] <;> ring
  · norm_num [Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four, Matrix.head_cons, Matrix.tail_cons, Fin.sum_univ_succ, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] <;> ring
  · norm_num [Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four, Matrix.head_cons, Matrix.tail_cons, Fin.sum_univ_succ, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] <;> ring
  · norm_num [Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four, Matrix.head_cons, Matrix.tail_cons, Fin.sum_univ_succ, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] <;> ring
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainGeometryFinal.LowCell6

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainGeometryFinal.LowCell6

set_option maxHeartbeats 0 in
theorem _root_.solution (a b m : ℝ)
    (h0 : (21 / 25 : ℝ) ≤ (1 : ℝ) * a + (0 : ℝ))
    (h1 : (-1 : ℝ) ≤ (-1 : ℝ) * a + (0 : ℝ))
    (h2 : (12 / 25 : ℝ) ≤ (1 : ℝ) * b + (0 : ℝ))
    (h3 : (-18 / 25 : ℝ) ≤ (-1 : ℝ) * b + (0 : ℝ))
    (h4 : (0 : ℝ) ≤ (1 : ℝ) * m + (0 : ℝ))
    (h5 : (-23 / 50 : ℝ) ≤ (-1 : ℝ) * m + (0 : ℝ))
    (h6 : (0 : ℝ) ≤ (1 : ℝ) * a + (-1 : ℝ) * b + (0 : ℝ))
    (h7 : (1 : ℝ) ≤ (1 : ℝ) * a + (1 : ℝ) * b + (1 : ℝ) * m + (0 : ℝ))
    (h8 : (4 / 25 : ℝ) ≤ (1 : ℝ) * a + (1 : ℝ) * b + (0 : ℝ))
    (h9 : (4 / 25 : ℝ) ≤ (1 : ℝ) * b + (1 : ℝ) * m + (0 : ℝ))
    (h10 : (-19 / 50 : ℝ) ≤ (1 : ℝ) * a + (-19 / 50 : ℝ) * b + (-19 / 50 : ℝ) * m + (0 : ℝ))
    (h11 : (-19 / 50 : ℝ) ≤ (-19 / 50 : ℝ) * a + (1 : ℝ) * b + (-19 / 50 : ℝ) * m + (0 : ℝ))
    (h12 : (-19 / 50 : ℝ) ≤ (-19 / 50 : ℝ) * a + (-19 / 50 : ℝ) * b + (1 : ℝ) * m + (0 : ℝ))
    : ∃ w : Fin 8 → ℝ, (∀ i, 0 ≤ w i) ∧ (∑ i, w i) = 1 ∧
      (∑ i, w i * vertices i 0) = a ∧ (∑ i, w i * vertices i 1) = b ∧
      (∑ i, w i * vertices i 2) = m := by
  simp only [vertices]
  by_cases hs1 : 0 ≤ (-25 / 4 : ℝ) * a + (25 / 6 : ℝ) * b + (13 / 4 : ℝ)
  ·
    by_cases hs2 : 0 ≤ (-2375 / 1692 : ℝ) * a + (-25 / 6 : ℝ) * b + (1250 / 423 : ℝ) * m + (4771 / 1692 : ℝ)
    ·
      by_cases hs3 : 0 ≤ (-2050 / 423 : ℝ) * a + (-1250 / 423 : ℝ) * m + (2297 / 423 : ℝ)
      ·
        have hq0 : 0 ≤ (25 / 2 : ℝ) * a + (-21 / 2 : ℝ) := by first | assumption | linarith
        have hq1 : 0 ≤ (-25 / 4 : ℝ) * a + (25 / 6 : ℝ) * b + (13 / 4 : ℝ) := by first | assumption | linarith
        have hq2 : 0 ≤ (-2375 / 1692 : ℝ) * a + (-25 / 6 : ℝ) * b + (1250 / 423 : ℝ) * m + (4771 / 1692 : ℝ) := by first | assumption | linarith
        have hq3 : 0 ≤ (-2050 / 423 : ℝ) * a + (-1250 / 423 : ℝ) * m + (2297 / 423 : ℝ) := by first | assumption | linarith
        exact tetra0 a b m hq0 hq1 hq2 hq3
      ·
        have hq0 : 0 ≤ (-625 / 82 : ℝ) * m + (575 / 164 : ℝ) := by first | assumption | linarith
        have hq1 : 0 ≤ (25 / 4 : ℝ) * a + (625 / 164 : ℝ) * m + (-2297 / 328 : ℝ) := by first | assumption | linarith
        have hq2 : 0 ≤ (-25 / 4 : ℝ) * a + (25 / 6 : ℝ) * b + (13 / 4 : ℝ) := by first | assumption | linarith
        have hq3 : 0 ≤ (-25 / 6 : ℝ) * b + (625 / 164 : ℝ) * m + (409 / 328 : ℝ) := by first | assumption | linarith
        exact tetra8 a b m hq0 hq1 hq2 hq3
    ·
      by_cases hs6 : 0 ≤ (-2525 / 309 : ℝ) * a + (-475 / 309 : ℝ) * b + (1250 / 309 : ℝ) * m + (2197 / 309 : ℝ)
      ·
        by_cases hs7 : 0 ≤ (-25 / 4 : ℝ) * a + (-25 / 6 : ℝ) * b + (33 / 4 : ℝ)
        ·
          have hq0 : 0 ≤ (25 / 2 : ℝ) * a + (-21 / 2 : ℝ) := by first | assumption | linarith
          have hq1 : 0 ≤ (-2525 / 309 : ℝ) * a + (-475 / 309 : ℝ) * b + (1250 / 309 : ℝ) * m + (2197 / 309 : ℝ) := by first | assumption | linarith
          have hq2 : 0 ≤ (-25 / 4 : ℝ) * a + (-25 / 6 : ℝ) * b + (33 / 4 : ℝ) := by first | assumption | linarith
          have hq3 : 0 ≤ (2375 / 1236 : ℝ) * a + (1175 / 206 : ℝ) * b + (-1250 / 309 : ℝ) * m + (-4771 / 1236 : ℝ) := by first | assumption | linarith
          exact tetra1 a b m hq0 hq1 hq2 hq3
        ·
          by_cases hs9 : 0 ≤ (475 / 1388 : ℝ) * a + (-25 / 6 : ℝ) * b + (1250 / 347 : ℝ) * m + (1389 / 1388 : ℝ)
          ·
            have hq0 : 0 ≤ (-625 / 82 : ℝ) * m + (575 / 164 : ℝ) := by first | assumption | linarith
            have hq1 : 0 ≤ (25 / 4 : ℝ) * a + (625 / 164 : ℝ) * m + (-2297 / 328 : ℝ) := by first | assumption | linarith
            have hq2 : 0 ≤ (-25 / 4 : ℝ) * a + (25 / 6 : ℝ) * b + (13 / 4 : ℝ) := by first | assumption | linarith
            have hq3 : 0 ≤ (-25 / 6 : ℝ) * b + (625 / 164 : ℝ) * m + (409 / 328 : ℝ) := by first | assumption | linarith
            exact tetra8 a b m hq0 hq1 hq2 hq3
          ·
            by_cases hs11 : 0 ≤ (1575 / 233 : ℝ) * a + (-475 / 233 : ℝ) * b + (1250 / 233 : ℝ) * m + (-1575 / 233 : ℝ)
            ·
              by_cases hs12 : 0 ≤ (25 / 4 : ℝ) * a + (-25 / 6 : ℝ) * b + (-13 / 4 : ℝ)
              ·
                have hq0 : 0 ≤ (-25 / 2 : ℝ) * a + (25 / 2 : ℝ) := by first | assumption | linarith
                have hq1 : 0 ≤ (1575 / 233 : ℝ) * a + (-475 / 233 : ℝ) * b + (1250 / 233 : ℝ) * m + (-1575 / 233 : ℝ) := by first | assumption | linarith
                have hq2 : 0 ≤ (25 / 4 : ℝ) * a + (-25 / 6 : ℝ) * b + (-13 / 4 : ℝ) := by first | assumption | linarith
                have hq3 : 0 ≤ (-475 / 932 : ℝ) * a + (8675 / 1398 : ℝ) * b + (-1250 / 233 : ℝ) * m + (-1389 / 932 : ℝ) := by first | assumption | linarith
                exact tetra3 a b m hq0 hq1 hq2 hq3
              ·
                by_cases hs14 : 0 ≤ (25 / 4 : ℝ) * a + (-25 / 6 : ℝ) * b + (-13 / 4 : ℝ)
                ·
                  have hq0 : 0 ≤ (25 / 3 : ℝ) * b + (-4 : ℝ) := by first | assumption | linarith
                  have hq1 : 0 ≤ (25 / 4 : ℝ) * a + (-25 / 6 : ℝ) * b + (-13 / 4 : ℝ) := by first | assumption | linarith
                  have hq2 : 0 ≤ (-25 / 4 : ℝ) * a + (-2375 / 2538 : ℝ) * b + (1250 / 423 : ℝ) * m + (9035 / 1692 : ℝ) := by first | assumption | linarith
                  have hq3 : 0 ≤ (-4100 / 1269 : ℝ) * b + (-1250 / 423 : ℝ) * m + (1231 / 423 : ℝ) := by first | assumption | linarith
                  exact tetra4 a b m hq0 hq1 hq2 hq3
                ·
                  by_cases hs16 : 0 ≤ (-475 / 347 : ℝ) * a + (-5525 / 1041 : ℝ) * b + (1250 / 347 : ℝ) * m + (1131 / 347 : ℝ)
                  ·
                    have hq0 : 0 ≤ (25 / 3 : ℝ) * b + (-4 : ℝ) := by first | assumption | linarith
                    have hq1 : 0 ≤ (-475 / 347 : ℝ) * a + (-5525 / 1041 : ℝ) * b + (1250 / 347 : ℝ) * m + (1131 / 347 : ℝ) := by first | assumption | linarith
                    have hq2 : 0 ≤ (-25 / 4 : ℝ) * a + (-25 / 6 : ℝ) * b + (33 / 4 : ℝ) := by first | assumption | linarith
                    have hq3 : 0 ≤ (10575 / 1388 : ℝ) * a + (2375 / 2082 : ℝ) * b + (-1250 / 347 : ℝ) * m + (-9035 / 1388 : ℝ) := by first | assumption | linarith
                    exact tetra5 a b m hq0 hq1 hq2 hq3
                  ·
                    by_cases hs18 : 0 ≤ (4100 / 927 : ℝ) * b + (-1250 / 309 : ℝ) * m + (-409 / 309 : ℝ)
                    ·
                      have hq0 : 0 ≤ (-25 / 3 : ℝ) * b + (6 : ℝ) := by first | assumption | linarith
                      have hq1 : 0 ≤ (25 / 4 : ℝ) * a + (25 / 6 : ℝ) * b + (-33 / 4 : ℝ) := by first | assumption | linarith
                      have hq2 : 0 ≤ (-25 / 4 : ℝ) * a + (-475 / 1854 : ℝ) * b + (1250 / 309 : ℝ) * m + (5653 / 1236 : ℝ) := by first | assumption | linarith
                      have hq3 : 0 ≤ (4100 / 927 : ℝ) * b + (-1250 / 309 : ℝ) * m + (-409 / 309 : ℝ) := by first | assumption | linarith
                      exact tetra6 a b m hq0 hq1 hq2 hq3
                    ·
                      have hq0 : 0 ≤ (-625 / 82 : ℝ) * m + (575 / 164 : ℝ) := by first | assumption | linarith
                      have hq1 : 0 ≤ (25 / 4 : ℝ) * a + (625 / 164 : ℝ) * m + (-2297 / 328 : ℝ) := by first | assumption | linarith
                      have hq2 : 0 ≤ (-25 / 4 : ℝ) * a + (25 / 6 : ℝ) * b + (13 / 4 : ℝ) := by first | assumption | linarith
                      have hq3 : 0 ≤ (-25 / 6 : ℝ) * b + (625 / 164 : ℝ) * m + (409 / 328 : ℝ) := by first | assumption | linarith
                      exact tetra8 a b m hq0 hq1 hq2 hq3
            ·
              by_cases hs21 : 0 ≤ (25 / 4 : ℝ) * a + (-25 / 6 : ℝ) * b + (-13 / 4 : ℝ)
              ·
                have hq0 : 0 ≤ (25 / 3 : ℝ) * b + (-4 : ℝ) := by first | assumption | linarith
                have hq1 : 0 ≤ (25 / 4 : ℝ) * a + (-25 / 6 : ℝ) * b + (-13 / 4 : ℝ) := by first | assumption | linarith
                have hq2 : 0 ≤ (-25 / 4 : ℝ) * a + (-2375 / 2538 : ℝ) * b + (1250 / 423 : ℝ) * m + (9035 / 1692 : ℝ) := by first | assumption | linarith
                have hq3 : 0 ≤ (-4100 / 1269 : ℝ) * b + (-1250 / 423 : ℝ) * m + (1231 / 423 : ℝ) := by first | assumption | linarith
                exact tetra4 a b m hq0 hq1 hq2 hq3
              ·
                by_cases hs23 : 0 ≤ (-475 / 347 : ℝ) * a + (-5525 / 1041 : ℝ) * b + (1250 / 347 : ℝ) * m + (1131 / 347 : ℝ)
                ·
                  have hq0 : 0 ≤ (25 / 3 : ℝ) * b + (-4 : ℝ) := by first | assumption | linarith
                  have hq1 : 0 ≤ (-475 / 347 : ℝ) * a + (-5525 / 1041 : ℝ) * b + (1250 / 347 : ℝ) * m + (1131 / 347 : ℝ) := by first | assumption | linarith
                  have hq2 : 0 ≤ (-25 / 4 : ℝ) * a + (-25 / 6 : ℝ) * b + (33 / 4 : ℝ) := by first | assumption | linarith
                  have hq3 : 0 ≤ (10575 / 1388 : ℝ) * a + (2375 / 2082 : ℝ) * b + (-1250 / 347 : ℝ) * m + (-9035 / 1388 : ℝ) := by first | assumption | linarith
                  exact tetra5 a b m hq0 hq1 hq2 hq3
                ·
                  by_cases hs25 : 0 ≤ (4100 / 927 : ℝ) * b + (-1250 / 309 : ℝ) * m + (-409 / 309 : ℝ)
                  ·
                    have hq0 : 0 ≤ (-25 / 3 : ℝ) * b + (6 : ℝ) := by first | assumption | linarith
                    have hq1 : 0 ≤ (25 / 4 : ℝ) * a + (25 / 6 : ℝ) * b + (-33 / 4 : ℝ) := by first | assumption | linarith
                    have hq2 : 0 ≤ (-25 / 4 : ℝ) * a + (-475 / 1854 : ℝ) * b + (1250 / 309 : ℝ) * m + (5653 / 1236 : ℝ) := by first | assumption | linarith
                    have hq3 : 0 ≤ (4100 / 927 : ℝ) * b + (-1250 / 309 : ℝ) * m + (-409 / 309 : ℝ) := by first | assumption | linarith
                    exact tetra6 a b m hq0 hq1 hq2 hq3
                  ·
                    have hq0 : 0 ≤ (-625 / 82 : ℝ) * m + (575 / 164 : ℝ) := by first | assumption | linarith
                    have hq1 : 0 ≤ (25 / 4 : ℝ) * a + (625 / 164 : ℝ) * m + (-2297 / 328 : ℝ) := by first | assumption | linarith
                    have hq2 : 0 ≤ (-25 / 4 : ℝ) * a + (25 / 6 : ℝ) * b + (13 / 4 : ℝ) := by first | assumption | linarith
                    have hq3 : 0 ≤ (-25 / 6 : ℝ) * b + (625 / 164 : ℝ) * m + (409 / 328 : ℝ) := by first | assumption | linarith
                    exact tetra8 a b m hq0 hq1 hq2 hq3
      ·
        by_cases hs28 : 0 ≤ (25 / 4 : ℝ) * a + (25 / 6 : ℝ) * b + (-33 / 4 : ℝ)
        ·
          by_cases hs29 : 0 ≤ (475 / 1388 : ℝ) * a + (-25 / 6 : ℝ) * b + (1250 / 347 : ℝ) * m + (1389 / 1388 : ℝ)
          ·
            have hq0 : 0 ≤ (-625 / 82 : ℝ) * m + (575 / 164 : ℝ) := by first | assumption | linarith
            have hq1 : 0 ≤ (25 / 4 : ℝ) * a + (625 / 164 : ℝ) * m + (-2297 / 328 : ℝ) := by first | assumption | linarith
            have hq2 : 0 ≤ (-25 / 4 : ℝ) * a + (25 / 6 : ℝ) * b + (13 / 4 : ℝ) := by first | assumption | linarith
            have hq3 : 0 ≤ (-25 / 6 : ℝ) * b + (625 / 164 : ℝ) * m + (409 / 328 : ℝ) := by first | assumption | linarith
            exact tetra8 a b m hq0 hq1 hq2 hq3
          ·
            by_cases hs31 : 0 ≤ (1575 / 233 : ℝ) * a + (-475 / 233 : ℝ) * b + (1250 / 233 : ℝ) * m + (-1575 / 233 : ℝ)
            ·
              by_cases hs32 : 0 ≤ (25 / 4 : ℝ) * a + (-25 / 6 : ℝ) * b + (-13 / 4 : ℝ)
              ·
                have hq0 : 0 ≤ (-25 / 2 : ℝ) * a + (25 / 2 : ℝ) := by first | assumption | linarith
                have hq1 : 0 ≤ (1575 / 233 : ℝ) * a + (-475 / 233 : ℝ) * b + (1250 / 233 : ℝ) * m + (-1575 / 233 : ℝ) := by first | assumption | linarith
                have hq2 : 0 ≤ (25 / 4 : ℝ) * a + (-25 / 6 : ℝ) * b + (-13 / 4 : ℝ) := by first | assumption | linarith
                have hq3 : 0 ≤ (-475 / 932 : ℝ) * a + (8675 / 1398 : ℝ) * b + (-1250 / 233 : ℝ) * m + (-1389 / 932 : ℝ) := by first | assumption | linarith
                exact tetra3 a b m hq0 hq1 hq2 hq3
              ·
                by_cases hs34 : 0 ≤ (25 / 4 : ℝ) * a + (-25 / 6 : ℝ) * b + (-13 / 4 : ℝ)
                ·
                  have hq0 : 0 ≤ (-25 / 3 : ℝ) * b + (6 : ℝ) := by first | assumption | linarith
                  have hq1 : 0 ≤ (-475 / 233 : ℝ) * a + (2675 / 699 : ℝ) * b + (1250 / 233 : ℝ) * m + (-509 / 233 : ℝ) := by first | assumption | linarith
                  have hq2 : 0 ≤ (-25 / 4 : ℝ) * a + (25 / 6 : ℝ) * b + (13 / 4 : ℝ) := by first | assumption | linarith
                  have hq3 : 0 ≤ (7725 / 932 : ℝ) * a + (475 / 1398 : ℝ) * b + (-1250 / 233 : ℝ) * m + (-5653 / 932 : ℝ) := by first | assumption | linarith
                  exact tetra7 a b m hq0 hq1 hq2 hq3
                ·
                  by_cases hs36 : 0 ≤ (-475 / 347 : ℝ) * a + (-5525 / 1041 : ℝ) * b + (1250 / 347 : ℝ) * m + (1131 / 347 : ℝ)
                  ·
                    have hq0 : 0 ≤ (25 / 3 : ℝ) * b + (-4 : ℝ) := by first | assumption | linarith
                    have hq1 : 0 ≤ (-475 / 347 : ℝ) * a + (-5525 / 1041 : ℝ) * b + (1250 / 347 : ℝ) * m + (1131 / 347 : ℝ) := by first | assumption | linarith
                    have hq2 : 0 ≤ (-25 / 4 : ℝ) * a + (-25 / 6 : ℝ) * b + (33 / 4 : ℝ) := by first | assumption | linarith
                    have hq3 : 0 ≤ (10575 / 1388 : ℝ) * a + (2375 / 2082 : ℝ) * b + (-1250 / 347 : ℝ) * m + (-9035 / 1388 : ℝ) := by first | assumption | linarith
                    exact tetra5 a b m hq0 hq1 hq2 hq3
                  ·
                    by_cases hs38 : 0 ≤ (-25 / 4 : ℝ) * a + (-475 / 1854 : ℝ) * b + (1250 / 309 : ℝ) * m + (5653 / 1236 : ℝ)
                    ·
                      by_cases hs39 : 0 ≤ (4100 / 927 : ℝ) * b + (-1250 / 309 : ℝ) * m + (-409 / 309 : ℝ)
                      ·
                        have hq0 : 0 ≤ (-25 / 3 : ℝ) * b + (6 : ℝ) := by first | assumption | linarith
                        have hq1 : 0 ≤ (25 / 4 : ℝ) * a + (25 / 6 : ℝ) * b + (-33 / 4 : ℝ) := by first | assumption | linarith
                        have hq2 : 0 ≤ (-25 / 4 : ℝ) * a + (-475 / 1854 : ℝ) * b + (1250 / 309 : ℝ) * m + (5653 / 1236 : ℝ) := by first | assumption | linarith
                        have hq3 : 0 ≤ (4100 / 927 : ℝ) * b + (-1250 / 309 : ℝ) * m + (-409 / 309 : ℝ) := by first | assumption | linarith
                        exact tetra6 a b m hq0 hq1 hq2 hq3
                      ·
                        have hq0 : 0 ≤ (-625 / 82 : ℝ) * m + (575 / 164 : ℝ) := by first | assumption | linarith
                        have hq1 : 0 ≤ (25 / 4 : ℝ) * a + (625 / 164 : ℝ) * m + (-2297 / 328 : ℝ) := by first | assumption | linarith
                        have hq2 : 0 ≤ (-25 / 4 : ℝ) * a + (25 / 6 : ℝ) * b + (13 / 4 : ℝ) := by first | assumption | linarith
                        have hq3 : 0 ≤ (-25 / 6 : ℝ) * b + (625 / 164 : ℝ) * m + (409 / 328 : ℝ) := by first | assumption | linarith
                        exact tetra8 a b m hq0 hq1 hq2 hq3
                    ·
                      have hq0 : 0 ≤ (-25 / 3 : ℝ) * b + (6 : ℝ) := by first | assumption | linarith
                      have hq1 : 0 ≤ (-475 / 233 : ℝ) * a + (2675 / 699 : ℝ) * b + (1250 / 233 : ℝ) * m + (-509 / 233 : ℝ) := by first | assumption | linarith
                      have hq2 : 0 ≤ (-25 / 4 : ℝ) * a + (25 / 6 : ℝ) * b + (13 / 4 : ℝ) := by first | assumption | linarith
                      have hq3 : 0 ≤ (7725 / 932 : ℝ) * a + (475 / 1398 : ℝ) * b + (-1250 / 233 : ℝ) * m + (-5653 / 932 : ℝ) := by first | assumption | linarith
                      exact tetra7 a b m hq0 hq1 hq2 hq3
            ·
              by_cases hs43 : 0 ≤ (25 / 4 : ℝ) * a + (-25 / 6 : ℝ) * b + (-13 / 4 : ℝ)
              ·
                have hq0 : 0 ≤ (-475 / 164 : ℝ) * a + (-475 / 164 : ℝ) * b + (625 / 82 : ℝ) * m + (475 / 164 : ℝ) := by first | assumption | linarith
                have hq1 : 0 ≤ (-1575 / 328 : ℝ) * a + (475 / 328 : ℝ) * b + (-625 / 164 : ℝ) * m + (1575 / 328 : ℝ) := by first | assumption | linarith
                have hq2 : 0 ≤ (25 / 4 : ℝ) * a + (25 / 6 : ℝ) * b + (-33 / 4 : ℝ) := by first | assumption | linarith
                have hq3 : 0 ≤ (475 / 328 : ℝ) * a + (-2675 / 984 : ℝ) * b + (-625 / 164 : ℝ) * m + (509 / 328 : ℝ) := by first | assumption | linarith
                exact tetra10 a b m hq0 hq1 hq2 hq3
              ·
                by_cases hs45 : 0 ≤ (-475 / 347 : ℝ) * a + (-5525 / 1041 : ℝ) * b + (1250 / 347 : ℝ) * m + (1131 / 347 : ℝ)
                ·
                  have hq0 : 0 ≤ (25 / 3 : ℝ) * b + (-4 : ℝ) := by first | assumption | linarith
                  have hq1 : 0 ≤ (-475 / 347 : ℝ) * a + (-5525 / 1041 : ℝ) * b + (1250 / 347 : ℝ) * m + (1131 / 347 : ℝ) := by first | assumption | linarith
                  have hq2 : 0 ≤ (-25 / 4 : ℝ) * a + (-25 / 6 : ℝ) * b + (33 / 4 : ℝ) := by first | assumption | linarith
                  have hq3 : 0 ≤ (10575 / 1388 : ℝ) * a + (2375 / 2082 : ℝ) * b + (-1250 / 347 : ℝ) * m + (-9035 / 1388 : ℝ) := by first | assumption | linarith
                  exact tetra5 a b m hq0 hq1 hq2 hq3
                ·
                  by_cases hs47 : 0 ≤ (-25 / 4 : ℝ) * a + (-475 / 1854 : ℝ) * b + (1250 / 309 : ℝ) * m + (5653 / 1236 : ℝ)
                  ·
                    have hq0 : 0 ≤ (-25 / 3 : ℝ) * b + (6 : ℝ) := by first | assumption | linarith
                    have hq1 : 0 ≤ (25 / 4 : ℝ) * a + (25 / 6 : ℝ) * b + (-33 / 4 : ℝ) := by first | assumption | linarith
                    have hq2 : 0 ≤ (-25 / 4 : ℝ) * a + (-475 / 1854 : ℝ) * b + (1250 / 309 : ℝ) * m + (5653 / 1236 : ℝ) := by first | assumption | linarith
                    have hq3 : 0 ≤ (4100 / 927 : ℝ) * b + (-1250 / 309 : ℝ) * m + (-409 / 309 : ℝ) := by first | assumption | linarith
                    exact tetra6 a b m hq0 hq1 hq2 hq3
                  ·
                    by_cases hs49 : 0 ≤ (-475 / 233 : ℝ) * a + (2675 / 699 : ℝ) * b + (1250 / 233 : ℝ) * m + (-509 / 233 : ℝ)
                    ·
                      have hq0 : 0 ≤ (-25 / 3 : ℝ) * b + (6 : ℝ) := by first | assumption | linarith
                      have hq1 : 0 ≤ (-475 / 233 : ℝ) * a + (2675 / 699 : ℝ) * b + (1250 / 233 : ℝ) * m + (-509 / 233 : ℝ) := by first | assumption | linarith
                      have hq2 : 0 ≤ (-25 / 4 : ℝ) * a + (25 / 6 : ℝ) * b + (13 / 4 : ℝ) := by first | assumption | linarith
                      have hq3 : 0 ≤ (7725 / 932 : ℝ) * a + (475 / 1398 : ℝ) * b + (-1250 / 233 : ℝ) * m + (-5653 / 932 : ℝ) := by first | assumption | linarith
                      exact tetra7 a b m hq0 hq1 hq2 hq3
                    ·
                      have hq0 : 0 ≤ (-475 / 164 : ℝ) * a + (-475 / 164 : ℝ) * b + (625 / 82 : ℝ) * m + (475 / 164 : ℝ) := by first | assumption | linarith
                      have hq1 : 0 ≤ (-1575 / 328 : ℝ) * a + (475 / 328 : ℝ) * b + (-625 / 164 : ℝ) * m + (1575 / 328 : ℝ) := by first | assumption | linarith
                      have hq2 : 0 ≤ (25 / 4 : ℝ) * a + (25 / 6 : ℝ) * b + (-33 / 4 : ℝ) := by first | assumption | linarith
                      have hq3 : 0 ≤ (475 / 328 : ℝ) * a + (-2675 / 984 : ℝ) * b + (-625 / 164 : ℝ) * m + (509 / 328 : ℝ) := by first | assumption | linarith
                      exact tetra10 a b m hq0 hq1 hq2 hq3
        ·
          have hq0 : 0 ≤ (-475 / 164 : ℝ) * a + (-475 / 164 : ℝ) * b + (625 / 82 : ℝ) * m + (475 / 164 : ℝ) := by first | assumption | linarith
          have hq1 : 0 ≤ (475 / 328 : ℝ) * a + (5525 / 984 : ℝ) * b + (-625 / 164 : ℝ) * m + (-1131 / 328 : ℝ) := by first | assumption | linarith
          have hq2 : 0 ≤ (2525 / 328 : ℝ) * a + (475 / 328 : ℝ) * b + (-625 / 164 : ℝ) * m + (-2197 / 328 : ℝ) := by first | assumption | linarith
          have hq3 : 0 ≤ (-25 / 4 : ℝ) * a + (-25 / 6 : ℝ) * b + (33 / 4 : ℝ) := by first | assumption | linarith
          exact tetra11 a b m hq0 hq1 hq2 hq3
  ·
    by_cases hs53 : 0 ≤ (-2525 / 309 : ℝ) * a + (-475 / 309 : ℝ) * b + (1250 / 309 : ℝ) * m + (2197 / 309 : ℝ)
    ·
      by_cases hs54 : 0 ≤ (-25 / 4 : ℝ) * a + (-25 / 6 : ℝ) * b + (33 / 4 : ℝ)
      ·
        by_cases hs55 : 0 ≤ (2375 / 1236 : ℝ) * a + (1175 / 206 : ℝ) * b + (-1250 / 309 : ℝ) * m + (-4771 / 1236 : ℝ)
        ·
          have hq0 : 0 ≤ (25 / 2 : ℝ) * a + (-21 / 2 : ℝ) := by first | assumption | linarith
          have hq1 : 0 ≤ (-2525 / 309 : ℝ) * a + (-475 / 309 : ℝ) * b + (1250 / 309 : ℝ) * m + (2197 / 309 : ℝ) := by first | assumption | linarith
          have hq2 : 0 ≤ (-25 / 4 : ℝ) * a + (-25 / 6 : ℝ) * b + (33 / 4 : ℝ) := by first | assumption | linarith
          have hq3 : 0 ≤ (2375 / 1236 : ℝ) * a + (1175 / 206 : ℝ) * b + (-1250 / 309 : ℝ) * m + (-4771 / 1236 : ℝ) := by first | assumption | linarith
          exact tetra1 a b m hq0 hq1 hq2 hq3
        ·
          by_cases hs57 : 0 ≤ (25 / 4 : ℝ) * a + (25 / 6 : ℝ) * b + (-33 / 4 : ℝ)
          ·
            by_cases hs58 : 0 ≤ (2050 / 347 : ℝ) * a + (-1250 / 347 : ℝ) * m + (-1475 / 347 : ℝ)
            ·
              have hq0 : 0 ≤ (-25 / 2 : ℝ) * a + (25 / 2 : ℝ) := by first | assumption | linarith
              have hq1 : 0 ≤ (25 / 4 : ℝ) * a + (25 / 6 : ℝ) * b + (-33 / 4 : ℝ) := by first | assumption | linarith
              have hq2 : 0 ≤ (475 / 1388 : ℝ) * a + (-25 / 6 : ℝ) * b + (1250 / 347 : ℝ) * m + (1389 / 1388 : ℝ) := by first | assumption | linarith
              have hq3 : 0 ≤ (2050 / 347 : ℝ) * a + (-1250 / 347 : ℝ) * m + (-1475 / 347 : ℝ) := by first | assumption | linarith
              exact tetra2 a b m hq0 hq1 hq2 hq3
            ·
              have hq0 : 0 ≤ (-625 / 82 : ℝ) * m + (575 / 164 : ℝ) := by first | assumption | linarith
              have hq1 : 0 ≤ (25 / 6 : ℝ) * b + (625 / 164 : ℝ) * m + (-1231 / 328 : ℝ) := by first | assumption | linarith
              have hq2 : 0 ≤ (-25 / 4 : ℝ) * a + (625 / 164 : ℝ) * m + (1475 / 328 : ℝ) := by first | assumption | linarith
              have hq3 : 0 ≤ (25 / 4 : ℝ) * a + (-25 / 6 : ℝ) * b + (-13 / 4 : ℝ) := by first | assumption | linarith
              exact tetra9 a b m hq0 hq1 hq2 hq3
          ·
            by_cases hs61 : 0 ≤ (1575 / 233 : ℝ) * a + (-475 / 233 : ℝ) * b + (1250 / 233 : ℝ) * m + (-1575 / 233 : ℝ)
            ·
              by_cases hs62 : 0 ≤ (-475 / 932 : ℝ) * a + (8675 / 1398 : ℝ) * b + (-1250 / 233 : ℝ) * m + (-1389 / 932 : ℝ)
              ·
                have hq0 : 0 ≤ (-25 / 2 : ℝ) * a + (25 / 2 : ℝ) := by first | assumption | linarith
                have hq1 : 0 ≤ (1575 / 233 : ℝ) * a + (-475 / 233 : ℝ) * b + (1250 / 233 : ℝ) * m + (-1575 / 233 : ℝ) := by first | assumption | linarith
                have hq2 : 0 ≤ (25 / 4 : ℝ) * a + (-25 / 6 : ℝ) * b + (-13 / 4 : ℝ) := by first | assumption | linarith
                have hq3 : 0 ≤ (-475 / 932 : ℝ) * a + (8675 / 1398 : ℝ) * b + (-1250 / 233 : ℝ) * m + (-1389 / 932 : ℝ) := by first | assumption | linarith
                exact tetra3 a b m hq0 hq1 hq2 hq3
              ·
                by_cases hs64 : 0 ≤ (-25 / 4 : ℝ) * a + (-2375 / 2538 : ℝ) * b + (1250 / 423 : ℝ) * m + (9035 / 1692 : ℝ)
                ·
                  by_cases hs65 : 0 ≤ (-4100 / 1269 : ℝ) * b + (-1250 / 423 : ℝ) * m + (1231 / 423 : ℝ)
                  ·
                    have hq0 : 0 ≤ (25 / 3 : ℝ) * b + (-4 : ℝ) := by first | assumption | linarith
                    have hq1 : 0 ≤ (25 / 4 : ℝ) * a + (-25 / 6 : ℝ) * b + (-13 / 4 : ℝ) := by first | assumption | linarith
                    have hq2 : 0 ≤ (-25 / 4 : ℝ) * a + (-2375 / 2538 : ℝ) * b + (1250 / 423 : ℝ) * m + (9035 / 1692 : ℝ) := by first | assumption | linarith
                    have hq3 : 0 ≤ (-4100 / 1269 : ℝ) * b + (-1250 / 423 : ℝ) * m + (1231 / 423 : ℝ) := by first | assumption | linarith
                    exact tetra4 a b m hq0 hq1 hq2 hq3
                  ·
                    have hq0 : 0 ≤ (-625 / 82 : ℝ) * m + (575 / 164 : ℝ) := by first | assumption | linarith
                    have hq1 : 0 ≤ (25 / 6 : ℝ) * b + (625 / 164 : ℝ) * m + (-1231 / 328 : ℝ) := by first | assumption | linarith
                    have hq2 : 0 ≤ (-25 / 4 : ℝ) * a + (625 / 164 : ℝ) * m + (1475 / 328 : ℝ) := by first | assumption | linarith
                    have hq3 : 0 ≤ (25 / 4 : ℝ) * a + (-25 / 6 : ℝ) * b + (-13 / 4 : ℝ) := by first | assumption | linarith
                    exact tetra9 a b m hq0 hq1 hq2 hq3
                ·
                  have hq0 : 0 ≤ (25 / 3 : ℝ) * b + (-4 : ℝ) := by first | assumption | linarith
                  have hq1 : 0 ≤ (-475 / 347 : ℝ) * a + (-5525 / 1041 : ℝ) * b + (1250 / 347 : ℝ) * m + (1131 / 347 : ℝ) := by first | assumption | linarith
                  have hq2 : 0 ≤ (-25 / 4 : ℝ) * a + (-25 / 6 : ℝ) * b + (33 / 4 : ℝ) := by first | assumption | linarith
                  have hq3 : 0 ≤ (10575 / 1388 : ℝ) * a + (2375 / 2082 : ℝ) * b + (-1250 / 347 : ℝ) * m + (-9035 / 1388 : ℝ) := by first | assumption | linarith
                  exact tetra5 a b m hq0 hq1 hq2 hq3
            ·
              by_cases hs69 : 0 ≤ (-25 / 4 : ℝ) * a + (-2375 / 2538 : ℝ) * b + (1250 / 423 : ℝ) * m + (9035 / 1692 : ℝ)
              ·
                have hq0 : 0 ≤ (25 / 3 : ℝ) * b + (-4 : ℝ) := by first | assumption | linarith
                have hq1 : 0 ≤ (25 / 4 : ℝ) * a + (-25 / 6 : ℝ) * b + (-13 / 4 : ℝ) := by first | assumption | linarith
                have hq2 : 0 ≤ (-25 / 4 : ℝ) * a + (-2375 / 2538 : ℝ) * b + (1250 / 423 : ℝ) * m + (9035 / 1692 : ℝ) := by first | assumption | linarith
                have hq3 : 0 ≤ (-4100 / 1269 : ℝ) * b + (-1250 / 423 : ℝ) * m + (1231 / 423 : ℝ) := by first | assumption | linarith
                exact tetra4 a b m hq0 hq1 hq2 hq3
              ·
                have hq0 : 0 ≤ (25 / 3 : ℝ) * b + (-4 : ℝ) := by first | assumption | linarith
                have hq1 : 0 ≤ (-475 / 347 : ℝ) * a + (-5525 / 1041 : ℝ) * b + (1250 / 347 : ℝ) * m + (1131 / 347 : ℝ) := by first | assumption | linarith
                have hq2 : 0 ≤ (-25 / 4 : ℝ) * a + (-25 / 6 : ℝ) * b + (33 / 4 : ℝ) := by first | assumption | linarith
                have hq3 : 0 ≤ (10575 / 1388 : ℝ) * a + (2375 / 2082 : ℝ) * b + (-1250 / 347 : ℝ) * m + (-9035 / 1388 : ℝ) := by first | assumption | linarith
                exact tetra5 a b m hq0 hq1 hq2 hq3
      ·
        by_cases hs72 : 0 ≤ (2050 / 347 : ℝ) * a + (-1250 / 347 : ℝ) * m + (-1475 / 347 : ℝ)
        ·
          have hq0 : 0 ≤ (-25 / 2 : ℝ) * a + (25 / 2 : ℝ) := by first | assumption | linarith
          have hq1 : 0 ≤ (25 / 4 : ℝ) * a + (25 / 6 : ℝ) * b + (-33 / 4 : ℝ) := by first | assumption | linarith
          have hq2 : 0 ≤ (475 / 1388 : ℝ) * a + (-25 / 6 : ℝ) * b + (1250 / 347 : ℝ) * m + (1389 / 1388 : ℝ) := by first | assumption | linarith
          have hq3 : 0 ≤ (2050 / 347 : ℝ) * a + (-1250 / 347 : ℝ) * m + (-1475 / 347 : ℝ) := by first | assumption | linarith
          exact tetra2 a b m hq0 hq1 hq2 hq3
        ·
          have hq0 : 0 ≤ (-625 / 82 : ℝ) * m + (575 / 164 : ℝ) := by first | assumption | linarith
          have hq1 : 0 ≤ (25 / 6 : ℝ) * b + (625 / 164 : ℝ) * m + (-1231 / 328 : ℝ) := by first | assumption | linarith
          have hq2 : 0 ≤ (-25 / 4 : ℝ) * a + (625 / 164 : ℝ) * m + (1475 / 328 : ℝ) := by first | assumption | linarith
          have hq3 : 0 ≤ (25 / 4 : ℝ) * a + (-25 / 6 : ℝ) * b + (-13 / 4 : ℝ) := by first | assumption | linarith
          exact tetra9 a b m hq0 hq1 hq2 hq3
    ·
      by_cases hs75 : 0 ≤ (25 / 4 : ℝ) * a + (25 / 6 : ℝ) * b + (-33 / 4 : ℝ)
      ·
        by_cases hs76 : 0 ≤ (475 / 1388 : ℝ) * a + (-25 / 6 : ℝ) * b + (1250 / 347 : ℝ) * m + (1389 / 1388 : ℝ)
        ·
          by_cases hs77 : 0 ≤ (2050 / 347 : ℝ) * a + (-1250 / 347 : ℝ) * m + (-1475 / 347 : ℝ)
          ·
            have hq0 : 0 ≤ (-25 / 2 : ℝ) * a + (25 / 2 : ℝ) := by first | assumption | linarith
            have hq1 : 0 ≤ (25 / 4 : ℝ) * a + (25 / 6 : ℝ) * b + (-33 / 4 : ℝ) := by first | assumption | linarith
            have hq2 : 0 ≤ (475 / 1388 : ℝ) * a + (-25 / 6 : ℝ) * b + (1250 / 347 : ℝ) * m + (1389 / 1388 : ℝ) := by first | assumption | linarith
            have hq3 : 0 ≤ (2050 / 347 : ℝ) * a + (-1250 / 347 : ℝ) * m + (-1475 / 347 : ℝ) := by first | assumption | linarith
            exact tetra2 a b m hq0 hq1 hq2 hq3
          ·
            have hq0 : 0 ≤ (-625 / 82 : ℝ) * m + (575 / 164 : ℝ) := by first | assumption | linarith
            have hq1 : 0 ≤ (25 / 6 : ℝ) * b + (625 / 164 : ℝ) * m + (-1231 / 328 : ℝ) := by first | assumption | linarith
            have hq2 : 0 ≤ (-25 / 4 : ℝ) * a + (625 / 164 : ℝ) * m + (1475 / 328 : ℝ) := by first | assumption | linarith
            have hq3 : 0 ≤ (25 / 4 : ℝ) * a + (-25 / 6 : ℝ) * b + (-13 / 4 : ℝ) := by first | assumption | linarith
            exact tetra9 a b m hq0 hq1 hq2 hq3
        ·
          by_cases hs80 : 0 ≤ (1575 / 233 : ℝ) * a + (-475 / 233 : ℝ) * b + (1250 / 233 : ℝ) * m + (-1575 / 233 : ℝ)
          ·
            have hq0 : 0 ≤ (-25 / 2 : ℝ) * a + (25 / 2 : ℝ) := by first | assumption | linarith
            have hq1 : 0 ≤ (1575 / 233 : ℝ) * a + (-475 / 233 : ℝ) * b + (1250 / 233 : ℝ) * m + (-1575 / 233 : ℝ) := by first | assumption | linarith
            have hq2 : 0 ≤ (25 / 4 : ℝ) * a + (-25 / 6 : ℝ) * b + (-13 / 4 : ℝ) := by first | assumption | linarith
            have hq3 : 0 ≤ (-475 / 932 : ℝ) * a + (8675 / 1398 : ℝ) * b + (-1250 / 233 : ℝ) * m + (-1389 / 932 : ℝ) := by first | assumption | linarith
            exact tetra3 a b m hq0 hq1 hq2 hq3
          ·
            have hq0 : 0 ≤ (-475 / 164 : ℝ) * a + (-475 / 164 : ℝ) * b + (625 / 82 : ℝ) * m + (475 / 164 : ℝ) := by first | assumption | linarith
            have hq1 : 0 ≤ (-1575 / 328 : ℝ) * a + (475 / 328 : ℝ) * b + (-625 / 164 : ℝ) * m + (1575 / 328 : ℝ) := by first | assumption | linarith
            have hq2 : 0 ≤ (25 / 4 : ℝ) * a + (25 / 6 : ℝ) * b + (-33 / 4 : ℝ) := by first | assumption | linarith
            have hq3 : 0 ≤ (475 / 328 : ℝ) * a + (-2675 / 984 : ℝ) * b + (-625 / 164 : ℝ) * m + (509 / 328 : ℝ) := by first | assumption | linarith
            exact tetra10 a b m hq0 hq1 hq2 hq3
      ·
        by_cases hs83 : 0 ≤ (1575 / 233 : ℝ) * a + (-475 / 233 : ℝ) * b + (1250 / 233 : ℝ) * m + (-1575 / 233 : ℝ)
        ·
          have hq0 : 0 ≤ (25 / 3 : ℝ) * b + (-4 : ℝ) := by first | assumption | linarith
          have hq1 : 0 ≤ (-475 / 347 : ℝ) * a + (-5525 / 1041 : ℝ) * b + (1250 / 347 : ℝ) * m + (1131 / 347 : ℝ) := by first | assumption | linarith
          have hq2 : 0 ≤ (-25 / 4 : ℝ) * a + (-25 / 6 : ℝ) * b + (33 / 4 : ℝ) := by first | assumption | linarith
          have hq3 : 0 ≤ (10575 / 1388 : ℝ) * a + (2375 / 2082 : ℝ) * b + (-1250 / 347 : ℝ) * m + (-9035 / 1388 : ℝ) := by first | assumption | linarith
          exact tetra5 a b m hq0 hq1 hq2 hq3
        ·
          by_cases hs85 : 0 ≤ (-25 / 4 : ℝ) * a + (-2375 / 2538 : ℝ) * b + (1250 / 423 : ℝ) * m + (9035 / 1692 : ℝ)
          ·
            have hq0 : 0 ≤ (25 / 3 : ℝ) * b + (-4 : ℝ) := by first | assumption | linarith
            have hq1 : 0 ≤ (25 / 4 : ℝ) * a + (-25 / 6 : ℝ) * b + (-13 / 4 : ℝ) := by first | assumption | linarith
            have hq2 : 0 ≤ (-25 / 4 : ℝ) * a + (-2375 / 2538 : ℝ) * b + (1250 / 423 : ℝ) * m + (9035 / 1692 : ℝ) := by first | assumption | linarith
            have hq3 : 0 ≤ (-4100 / 1269 : ℝ) * b + (-1250 / 423 : ℝ) * m + (1231 / 423 : ℝ) := by first | assumption | linarith
            exact tetra4 a b m hq0 hq1 hq2 hq3
          ·
            by_cases hs87 : 0 ≤ (-475 / 347 : ℝ) * a + (-5525 / 1041 : ℝ) * b + (1250 / 347 : ℝ) * m + (1131 / 347 : ℝ)
            ·
              have hq0 : 0 ≤ (25 / 3 : ℝ) * b + (-4 : ℝ) := by first | assumption | linarith
              have hq1 : 0 ≤ (-475 / 347 : ℝ) * a + (-5525 / 1041 : ℝ) * b + (1250 / 347 : ℝ) * m + (1131 / 347 : ℝ) := by first | assumption | linarith
              have hq2 : 0 ≤ (-25 / 4 : ℝ) * a + (-25 / 6 : ℝ) * b + (33 / 4 : ℝ) := by first | assumption | linarith
              have hq3 : 0 ≤ (10575 / 1388 : ℝ) * a + (2375 / 2082 : ℝ) * b + (-1250 / 347 : ℝ) * m + (-9035 / 1388 : ℝ) := by first | assumption | linarith
              exact tetra5 a b m hq0 hq1 hq2 hq3
            ·
              have hq0 : 0 ≤ (-475 / 164 : ℝ) * a + (-475 / 164 : ℝ) * b + (625 / 82 : ℝ) * m + (475 / 164 : ℝ) := by first | assumption | linarith
              have hq1 : 0 ≤ (475 / 328 : ℝ) * a + (5525 / 984 : ℝ) * b + (-625 / 164 : ℝ) * m + (-1131 / 328 : ℝ) := by first | assumption | linarith
              have hq2 : 0 ≤ (2525 / 328 : ℝ) * a + (475 / 328 : ℝ) * b + (-625 / 164 : ℝ) * m + (-2197 / 328 : ℝ) := by first | assumption | linarith
              have hq3 : 0 ≤ (-25 / 4 : ℝ) * a + (-25 / 6 : ℝ) * b + (33 / 4 : ℝ) := by first | assumption | linarith
              exact tetra11 a b m hq0 hq1 hq2 hq3
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainGeometryFinal.LowCell6
