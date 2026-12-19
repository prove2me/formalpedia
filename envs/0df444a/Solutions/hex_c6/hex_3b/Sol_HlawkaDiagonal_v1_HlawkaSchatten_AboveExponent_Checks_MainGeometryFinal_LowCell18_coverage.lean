-- Prove2me | solution 1 for HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainGeometryFinal.LowCell18.coverage
-- status  : ACCEPTED   (prove)
-- author  : @savarin
-- created : 2026-12-18T04:09:07.737094+00:00
-- url     : https://prove2.me/submissions/dc523690-c23c-4904-99b1-d42fd2215d55

import Definitions.hex_06.hex_8e.Def_HlawkaDiagonal_v1_Data_FinalSupport_AboveExponent_Checks_MainGeometryFinal_LowCell18Final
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

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainGeometryFinal.LowCell18

set_option maxHeartbeats 0 in
private theorem tetra0 (a b m : ℝ)
    (hq0 : 0 ≤ (40 / 7 : ℝ) * a + (-26 / 7 : ℝ))
    (hq1 : 0 ≤ (-24340 / 19761 : ℝ) * a + (1900 / 941 : ℝ) * m + (-2533 / 19761 : ℝ))
    (hq2 : 0 ≤ (-24340 / 19761 : ℝ) * a + (-5000 / 941 : ℝ) * b + (39971 / 19761 : ℝ))
    (hq3 : 0 ≤ (-64240 / 19761 : ℝ) * a + (5000 / 941 : ℝ) * b + (-1900 / 941 : ℝ) * m + (55721 / 19761 : ℝ))
    : ∃ w : Fin 6 → ℝ, (∀ i, 0 ≤ w i) ∧ (∑ i, w i) = 1 ∧
      (∑ i, w i * vertices i 0) = a ∧ (∑ i, w i * vertices i 1) = b ∧
      (∑ i, w i * vertices i 2) = m := by
  simp only [vertices]
  refine ⟨![(-1840 / 6587 : ℝ) * a + (-5000 / 941 : ℝ) * b + (9246 / 6587 : ℝ), (-15140 / 6587 : ℝ) * a + (5000 / 941 : ℝ) * b + (-1900 / 941 : ℝ) * m + (14496 / 6587 : ℝ), (-1840 / 6587 : ℝ) * a + (1900 / 941 : ℝ) * m + (-4922 / 6587 : ℝ), (20 / 21 : ℝ) * a + (-13 / 21 : ℝ), (20 / 21 : ℝ) * a + (-13 / 21 : ℝ), (20 / 21 : ℝ) * a + (-13 / 21 : ℝ)], ?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i <;> simp only [Matrix.cons_val_zero', Matrix.cons_val_succ', Matrix.cons_val_fin_one] <;> linarith only [hq0, hq1, hq2, hq3]
  · norm_num [Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four, Matrix.head_cons, Matrix.tail_cons, Fin.sum_univ_succ, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] <;> ring
  · norm_num [Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four, Matrix.head_cons, Matrix.tail_cons, Fin.sum_univ_succ, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] <;> ring
  · norm_num [Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four, Matrix.head_cons, Matrix.tail_cons, Fin.sum_univ_succ, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] <;> ring
  · norm_num [Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four, Matrix.head_cons, Matrix.tail_cons, Fin.sum_univ_succ, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] <;> ring
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainGeometryFinal.LowCell18

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainGeometryFinal.LowCell18

set_option maxHeartbeats 0 in
private theorem tetra1 (a b m : ℝ)
    (hq0 : 0 ≤ (-40 / 7 : ℝ) * a + (40 / 7 : ℝ))
    (hq1 : 0 ≤ (6085 / 1449 : ℝ) * a + (475 / 69 : ℝ) * m + (-21347 / 2898 : ℝ))
    (hq2 : 0 ≤ (6085 / 1449 : ℝ) * a + (-1250 / 69 : ℝ) * b + (-95 / 2898 : ℝ))
    (hq3 : 0 ≤ (-3890 / 1449 : ℝ) * a + (1250 / 69 : ℝ) * b + (-475 / 69 : ℝ) * m + (3890 / 1449 : ℝ))
    : ∃ w : Fin 6 → ℝ, (∀ i, 0 ≤ w i) ∧ (∑ i, w i) = 1 ∧
      (∑ i, w i * vertices i 0) = a ∧ (∑ i, w i * vertices i 1) = b ∧
      (∑ i, w i * vertices i 2) = m := by
  simp only [vertices]
  refine ⟨![(-20 / 21 : ℝ) * a + (20 / 21 : ℝ), (-20 / 21 : ℝ) * a + (20 / 21 : ℝ), (-20 / 21 : ℝ) * a + (20 / 21 : ℝ), (4705 / 1449 : ℝ) * a + (-1250 / 69 : ℝ) * b + (2665 / 2898 : ℝ), (-5270 / 1449 : ℝ) * a + (1250 / 69 : ℝ) * b + (-475 / 69 : ℝ) * m + (5270 / 1449 : ℝ), (4705 / 1449 : ℝ) * a + (475 / 69 : ℝ) * m + (-18587 / 2898 : ℝ)], ?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i <;> simp only [Matrix.cons_val_zero', Matrix.cons_val_succ', Matrix.cons_val_fin_one] <;> linarith only [hq0, hq1, hq2, hq3]
  · norm_num [Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four, Matrix.head_cons, Matrix.tail_cons, Fin.sum_univ_succ, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] <;> ring
  · norm_num [Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four, Matrix.head_cons, Matrix.tail_cons, Fin.sum_univ_succ, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] <;> ring
  · norm_num [Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four, Matrix.head_cons, Matrix.tail_cons, Fin.sum_univ_succ, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] <;> ring
  · norm_num [Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four, Matrix.head_cons, Matrix.tail_cons, Fin.sum_univ_succ, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] <;> ring
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainGeometryFinal.LowCell18

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainGeometryFinal.LowCell18

set_option maxHeartbeats 0 in
private theorem tetra2 (a b m : ℝ)
    (hq0 : 0 ≤ (-30000 / 1217 : ℝ) * b + (6900 / 1217 : ℝ))
    (hq1 : 0 ≤ (5000 / 941 : ℝ) * b + (1900 / 941 : ℝ) * m + (-2024 / 941 : ℝ))
    (hq2 : 0 ≤ (-20 / 7 : ℝ) * a + (8030000 / 1145197 : ℝ) * b + (-1900 / 941 : ℝ) * m + (17421246 / 8016379 : ℝ))
    (hq3 : 0 ≤ (20 / 7 : ℝ) * a + (15000 / 1217 : ℝ) * b + (-39971 / 8519 : ℝ))
    : ∃ w : Fin 6 → ℝ, (∀ i, 0 ≤ w i) ∧ (∑ i, w i) = 1 ∧
      (∑ i, w i * vertices i 0) = a ∧ (∑ i, w i * vertices i 1) = b ∧
      (∑ i, w i * vertices i 2) = m := by
  simp only [vertices]
  refine ⟨![(-5000 / 1217 : ℝ) * b + (1150 / 1217 : ℝ), (-20 / 7 : ℝ) * a + (3325000 / 1145197 : ℝ) * b + (-1900 / 941 : ℝ) * m + (24996296 / 8016379 : ℝ), (1380000 / 1145197 : ℝ) * b + (1900 / 941 : ℝ) * m + (-1381058 / 1145197 : ℝ), (-5000 / 1217 : ℝ) * b + (1150 / 1217 : ℝ), (20 / 7 : ℝ) * a + (10000 / 1217 : ℝ) * b + (-31921 / 8519 : ℝ), (-5000 / 1217 : ℝ) * b + (1150 / 1217 : ℝ)], ?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i <;> simp only [Matrix.cons_val_zero', Matrix.cons_val_succ', Matrix.cons_val_fin_one] <;> linarith only [hq0, hq1, hq2, hq3]
  · norm_num [Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four, Matrix.head_cons, Matrix.tail_cons, Fin.sum_univ_succ, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] <;> ring
  · norm_num [Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four, Matrix.head_cons, Matrix.tail_cons, Fin.sum_univ_succ, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] <;> ring
  · norm_num [Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four, Matrix.head_cons, Matrix.tail_cons, Fin.sum_univ_succ, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] <;> ring
  · norm_num [Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four, Matrix.head_cons, Matrix.tail_cons, Fin.sum_univ_succ, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] <;> ring
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainGeometryFinal.LowCell18

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainGeometryFinal.LowCell18

set_option maxHeartbeats 0 in
private theorem tetra3 (a b m : ℝ)
    (hq0 : 0 ≤ (-30000 / 1217 : ℝ) * b + (6900 / 1217 : ℝ))
    (hq1 : 0 ≤ (-20 / 7 : ℝ) * a + (15000 / 1217 : ℝ) * b + (190 / 8519 : ℝ))
    (hq2 : 0 ≤ (-475 / 69 : ℝ) * a + (2500 / 69 : ℝ) * b + (-475 / 69 : ℝ) * m + (125 / 46 : ℝ))
    (hq3 : 0 ≤ (4705 / 483 : ℝ) * a + (-2007500 / 83973 : ℝ) * b + (475 / 69 : ℝ) * m + (-2903541 / 391874 : ℝ))
    : ∃ w : Fin 6 → ℝ, (∀ i, 0 ≤ w i) ∧ (∑ i, w i) = 1 ∧
      (∑ i, w i * vertices i 0) = a ∧ (∑ i, w i * vertices i 1) = b ∧
      (∑ i, w i * vertices i 2) = m := by
  simp only [vertices]
  refine ⟨![(-5000 / 1217 : ℝ) * b + (1150 / 1217 : ℝ), (-5000 / 1217 : ℝ) * b + (1150 / 1217 : ℝ), (-20 / 7 : ℝ) * a + (10000 / 1217 : ℝ) * b + (8240 / 8519 : ℝ), (-5000 / 1217 : ℝ) * b + (1150 / 1217 : ℝ), (-475 / 69 : ℝ) * a + (2697500 / 83973 : ℝ) * b + (-475 / 69 : ℝ) * m + (205025 / 55982 : ℝ), (4705 / 483 : ℝ) * a + (-2352500 / 83973 : ℝ) * b + (475 / 69 : ℝ) * m + (-2533241 / 391874 : ℝ)], ?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i <;> simp only [Matrix.cons_val_zero', Matrix.cons_val_succ', Matrix.cons_val_fin_one] <;> linarith only [hq0, hq1, hq2, hq3]
  · norm_num [Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four, Matrix.head_cons, Matrix.tail_cons, Fin.sum_univ_succ, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] <;> ring
  · norm_num [Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four, Matrix.head_cons, Matrix.tail_cons, Fin.sum_univ_succ, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] <;> ring
  · norm_num [Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four, Matrix.head_cons, Matrix.tail_cons, Fin.sum_univ_succ, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] <;> ring
  · norm_num [Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four, Matrix.head_cons, Matrix.tail_cons, Fin.sum_univ_succ, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] <;> ring
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainGeometryFinal.LowCell18

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainGeometryFinal.LowCell18

set_option maxHeartbeats 0 in
private theorem tetra4 (a b m : ℝ)
    (hq0 : 0 ≤ (11400 / 1217 : ℝ) * m + (-5244 / 1217 : ℝ))
    (hq1 : 0 ≤ (-1250 / 69 : ℝ) * b + (-475 / 69 : ℝ) * m + (22 / 3 : ℝ))
    (hq2 : 0 ≤ (20 / 7 : ℝ) * a + (1250 / 69 : ℝ) * b + (184775 / 83973 : ℝ) * m + (-179819 / 25557 : ℝ))
    (hq3 : 0 ≤ (-20 / 7 : ℝ) * a + (-5700 / 1217 : ℝ) * m + (42694 / 8519 : ℝ))
    : ∃ w : Fin 6 → ℝ, (∀ i, 0 ≤ w i) ∧ (∑ i, w i) = 1 ∧
      (∑ i, w i * vertices i 0) = a ∧ (∑ i, w i * vertices i 1) = b ∧
      (∑ i, w i * vertices i 2) = m := by
  simp only [vertices]
  refine ⟨![(1900 / 1217 : ℝ) * m + (-874 / 1217 : ℝ), (-20 / 7 : ℝ) * a + (-3800 / 1217 : ℝ) * m + (36576 / 8519 : ℝ), (1900 / 1217 : ℝ) * m + (-874 / 1217 : ℝ), (-1250 / 69 : ℝ) * b + (-446975 / 83973 : ℝ) * m + (24152 / 3651 : ℝ), (20 / 7 : ℝ) * a + (1250 / 69 : ℝ) * b + (315875 / 83973 : ℝ) * m + (-198173 / 25557 : ℝ), (1900 / 1217 : ℝ) * m + (-874 / 1217 : ℝ)], ?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i <;> simp only [Matrix.cons_val_zero', Matrix.cons_val_succ', Matrix.cons_val_fin_one] <;> linarith only [hq0, hq1, hq2, hq3]
  · norm_num [Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four, Matrix.head_cons, Matrix.tail_cons, Fin.sum_univ_succ, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] <;> ring
  · norm_num [Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four, Matrix.head_cons, Matrix.tail_cons, Fin.sum_univ_succ, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] <;> ring
  · norm_num [Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four, Matrix.head_cons, Matrix.tail_cons, Fin.sum_univ_succ, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] <;> ring
  · norm_num [Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four, Matrix.head_cons, Matrix.tail_cons, Fin.sum_univ_succ, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] <;> ring
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainGeometryFinal.LowCell18

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainGeometryFinal.LowCell18

set_option maxHeartbeats 0 in
private theorem tetra5 (a b m : ℝ)
    (hq0 : 0 ≤ (11400 / 1217 : ℝ) * m + (-5244 / 1217 : ℝ))
    (hq1 : 0 ≤ (20 / 7 : ℝ) * a + (-5700 / 1217 : ℝ) * m + (2533 / 8519 : ℝ))
    (hq2 : 0 ≤ (-1900 / 941 : ℝ) * a + (5000 / 941 : ℝ) * b + (-3800 / 941 : ℝ) * m + (2774 / 941 : ℝ))
    (hq3 : 0 ≤ (-5520 / 6587 : ℝ) * a + (-5000 / 941 : ℝ) * b + (-739100 / 1145197 : ℝ) * m + (16543348 / 8016379 : ℝ))
    : ∃ w : Fin 6 → ℝ, (∀ i, 0 ≤ w i) ∧ (∑ i, w i) = 1 ∧
      (∑ i, w i * vertices i 0) = a ∧ (∑ i, w i * vertices i 1) = b ∧
      (∑ i, w i * vertices i 2) = m := by
  simp only [vertices]
  refine ⟨![(-5520 / 6587 : ℝ) * a + (-5000 / 941 : ℝ) * b + (1048800 / 1145197 : ℝ) * m + (10786310 / 8016379 : ℝ), (-1900 / 941 : ℝ) * a + (5000 / 941 : ℝ) * b + (-2836700 / 1145197 : ℝ) * m + (2553524 / 1145197 : ℝ), (1900 / 1217 : ℝ) * m + (-874 / 1217 : ℝ), (20 / 7 : ℝ) * a + (-3800 / 1217 : ℝ) * m + (-3585 / 8519 : ℝ), (1900 / 1217 : ℝ) * m + (-874 / 1217 : ℝ), (1900 / 1217 : ℝ) * m + (-874 / 1217 : ℝ)], ?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i <;> simp only [Matrix.cons_val_zero', Matrix.cons_val_succ', Matrix.cons_val_fin_one] <;> linarith only [hq0, hq1, hq2, hq3]
  · norm_num [Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four, Matrix.head_cons, Matrix.tail_cons, Fin.sum_univ_succ, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] <;> ring
  · norm_num [Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four, Matrix.head_cons, Matrix.tail_cons, Fin.sum_univ_succ, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] <;> ring
  · norm_num [Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four, Matrix.head_cons, Matrix.tail_cons, Fin.sum_univ_succ, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] <;> ring
  · norm_num [Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four, Matrix.head_cons, Matrix.tail_cons, Fin.sum_univ_succ, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] <;> ring
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainGeometryFinal.LowCell18

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainGeometryFinal.LowCell18

set_option maxHeartbeats 0 in
private theorem tetra6 (a b m : ℝ)
    (hq0 : 0 ≤ (-11400 / 1217 : ℝ) * a + (30000 / 1217 : ℝ) * b + (-11400 / 1217 : ℝ) * m + (11400 / 1217 : ℝ))
    (hq1 : 0 ≤ (1900 / 941 : ℝ) * a + (-5000 / 941 : ℝ) * b + (3800 / 941 : ℝ) * m + (-2774 / 941 : ℝ))
    (hq2 : 0 ≤ (-1544140 / 8016379 : ℝ) * a + (-8030000 / 1145197 : ℝ) * b + (739100 / 1145197 : ℝ) * m + (8989746 / 8016379 : ℝ))
    (hq3 : 0 ≤ (64240 / 8519 : ℝ) * a + (-15000 / 1217 : ℝ) * b + (5700 / 1217 : ℝ) * m + (-55721 / 8519 : ℝ))
    : ∃ w : Fin 6 → ℝ, (∀ i, 0 ≤ w i) ∧ (∑ i, w i) = 1 ∧
      (∑ i, w i * vertices i 0) = a ∧ (∑ i, w i * vertices i 1) = b ∧
      (∑ i, w i * vertices i 2) = m := by
  simp only [vertices]
  refine ⟨![(-14059440 / 8016379 : ℝ) * a + (-3325000 / 1145197 : ℝ) * b + (-1048800 / 1145197 : ℝ) * m + (21505046 / 8016379 : ℝ), (-1900 / 1217 : ℝ) * a + (5000 / 1217 : ℝ) * b + (-1900 / 1217 : ℝ) * m + (1900 / 1217 : ℝ), (524400 / 1145197 : ℝ) * a + (-1380000 / 1145197 : ℝ) * b + (2836700 / 1145197 : ℝ) * m + (-1588058 / 1145197 : ℝ), (50940 / 8519 : ℝ) * a + (-10000 / 1217 : ℝ) * b + (3800 / 1217 : ℝ) * m + (-42421 / 8519 : ℝ), (-1900 / 1217 : ℝ) * a + (5000 / 1217 : ℝ) * b + (-1900 / 1217 : ℝ) * m + (1900 / 1217 : ℝ), (-1900 / 1217 : ℝ) * a + (5000 / 1217 : ℝ) * b + (-1900 / 1217 : ℝ) * m + (1900 / 1217 : ℝ)], ?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i <;> simp only [Matrix.cons_val_zero', Matrix.cons_val_succ', Matrix.cons_val_fin_one] <;> linarith only [hq0, hq1, hq2, hq3]
  · norm_num [Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four, Matrix.head_cons, Matrix.tail_cons, Fin.sum_univ_succ, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] <;> ring
  · norm_num [Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four, Matrix.head_cons, Matrix.tail_cons, Fin.sum_univ_succ, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] <;> ring
  · norm_num [Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four, Matrix.head_cons, Matrix.tail_cons, Fin.sum_univ_succ, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] <;> ring
  · norm_num [Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four, Matrix.head_cons, Matrix.tail_cons, Fin.sum_univ_succ, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] <;> ring
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainGeometryFinal.LowCell18

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainGeometryFinal.LowCell18

set_option maxHeartbeats 0 in
private theorem tetra7 (a b m : ℝ)
    (hq0 : 0 ≤ (-11400 / 1217 : ℝ) * a + (30000 / 1217 : ℝ) * b + (-11400 / 1217 : ℝ) * m + (11400 / 1217 : ℝ))
    (hq1 : 0 ≤ (15560 / 8519 : ℝ) * a + (-15000 / 1217 : ℝ) * b + (5700 / 1217 : ℝ) * m + (-15560 / 8519 : ℝ))
    (hq2 : 0 ≤ (475 / 69 : ℝ) * a + (-2500 / 69 : ℝ) * b + (475 / 69 : ℝ) * m + (-125 / 46 : ℝ))
    (hq3 : 0 ≤ (386035 / 587811 : ℝ) * a + (2007500 / 83973 : ℝ) * b + (-184775 / 83973 : ℝ) * m + (-1498291 / 391874 : ℝ))
    : ∃ w : Fin 6 → ℝ, (∀ i, 0 ≤ w i) ∧ (∑ i, w i) = 1 ∧
      (∑ i, w i * vertices i 0) = a ∧ (∑ i, w i * vertices i 1) = b ∧
      (∑ i, w i * vertices i 2) = m := by
  simp only [vertices]
  refine ⟨![(-1900 / 1217 : ℝ) * a + (5000 / 1217 : ℝ) * b + (-1900 / 1217 : ℝ) * m + (1900 / 1217 : ℝ), (-1900 / 1217 : ℝ) * a + (5000 / 1217 : ℝ) * b + (-1900 / 1217 : ℝ) * m + (1900 / 1217 : ℝ), (2260 / 8519 : ℝ) * a + (-10000 / 1217 : ℝ) * b + (3800 / 1217 : ℝ) * m + (-2260 / 8519 : ℝ), (446975 / 83973 : ℝ) * a + (-2697500 / 83973 : ℝ) * b + (446975 / 83973 : ℝ) * m + (-64725 / 55982 : ℝ), (-1900 / 1217 : ℝ) * a + (5000 / 1217 : ℝ) * b + (-1900 / 1217 : ℝ) * m + (1900 / 1217 : ℝ), (-531665 / 587811 : ℝ) * a + (2352500 / 83973 : ℝ) * b + (-315875 / 83973 : ℝ) * m + (-886491 / 391874 : ℝ)], ?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i <;> simp only [Matrix.cons_val_zero', Matrix.cons_val_succ', Matrix.cons_val_fin_one] <;> linarith only [hq0, hq1, hq2, hq3]
  · norm_num [Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four, Matrix.head_cons, Matrix.tail_cons, Fin.sum_univ_succ, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] <;> ring
  · norm_num [Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four, Matrix.head_cons, Matrix.tail_cons, Fin.sum_univ_succ, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] <;> ring
  · norm_num [Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four, Matrix.head_cons, Matrix.tail_cons, Fin.sum_univ_succ, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] <;> ring
  · norm_num [Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four, Matrix.head_cons, Matrix.tail_cons, Fin.sum_univ_succ, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] <;> ring
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainGeometryFinal.LowCell18

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainGeometryFinal.LowCell18

set_option maxHeartbeats 0 in
theorem _root_.solution (a b m : ℝ)
    (h0 : (13 / 20 : ℝ) ≤ (1 : ℝ) * a + (0 : ℝ))
    (h1 : (-1 : ℝ) ≤ (-1 : ℝ) * a + (0 : ℝ))
    (h2 : (0 : ℝ) ≤ (1 : ℝ) * b + (0 : ℝ))
    (h3 : (-23 / 100 : ℝ) ≤ (-1 : ℝ) * b + (0 : ℝ))
    (h4 : (23 / 50 : ℝ) ≤ (1 : ℝ) * m + (0 : ℝ))
    (h5 : (-1 : ℝ) ≤ (-1 : ℝ) * m + (0 : ℝ))
    (h6 : (0 : ℝ) ≤ (1 : ℝ) * a + (-1 : ℝ) * b + (0 : ℝ))
    (h7 : (1 : ℝ) ≤ (1 : ℝ) * a + (1 : ℝ) * b + (1 : ℝ) * m + (0 : ℝ))
    (h8 : (4 / 25 : ℝ) ≤ (1 : ℝ) * a + (1 : ℝ) * b + (0 : ℝ))
    (h9 : (4 / 25 : ℝ) ≤ (1 : ℝ) * b + (1 : ℝ) * m + (0 : ℝ))
    (h10 : (-19 / 50 : ℝ) ≤ (1 : ℝ) * a + (-19 / 50 : ℝ) * b + (-19 / 50 : ℝ) * m + (0 : ℝ))
    (h11 : (-19 / 50 : ℝ) ≤ (-19 / 50 : ℝ) * a + (1 : ℝ) * b + (-19 / 50 : ℝ) * m + (0 : ℝ))
    (h12 : (-19 / 50 : ℝ) ≤ (-19 / 50 : ℝ) * a + (-19 / 50 : ℝ) * b + (1 : ℝ) * m + (0 : ℝ))
    : ∃ w : Fin 6 → ℝ, (∀ i, 0 ≤ w i) ∧ (∑ i, w i) = 1 ∧
      (∑ i, w i * vertices i 0) = a ∧ (∑ i, w i * vertices i 1) = b ∧
      (∑ i, w i * vertices i 2) = m := by
  simp only [vertices]
  by_cases hs1 : 0 ≤ (-24340 / 19761 : ℝ) * a + (1900 / 941 : ℝ) * m + (-2533 / 19761 : ℝ)
  ·
    by_cases hs2 : 0 ≤ (-24340 / 19761 : ℝ) * a + (-5000 / 941 : ℝ) * b + (39971 / 19761 : ℝ)
    ·
      by_cases hs3 : 0 ≤ (-64240 / 19761 : ℝ) * a + (5000 / 941 : ℝ) * b + (-1900 / 941 : ℝ) * m + (55721 / 19761 : ℝ)
      ·
        have hq0 : 0 ≤ (40 / 7 : ℝ) * a + (-26 / 7 : ℝ) := by first | assumption | linarith
        have hq1 : 0 ≤ (-24340 / 19761 : ℝ) * a + (1900 / 941 : ℝ) * m + (-2533 / 19761 : ℝ) := by first | assumption | linarith
        have hq2 : 0 ≤ (-24340 / 19761 : ℝ) * a + (-5000 / 941 : ℝ) * b + (39971 / 19761 : ℝ) := by first | assumption | linarith
        have hq3 : 0 ≤ (-64240 / 19761 : ℝ) * a + (5000 / 941 : ℝ) * b + (-1900 / 941 : ℝ) * m + (55721 / 19761 : ℝ) := by first | assumption | linarith
        exact tetra0 a b m hq0 hq1 hq2 hq3
      ·
        have hq0 : 0 ≤ (-11400 / 1217 : ℝ) * a + (30000 / 1217 : ℝ) * b + (-11400 / 1217 : ℝ) * m + (11400 / 1217 : ℝ) := by first | assumption | linarith
        have hq1 : 0 ≤ (1900 / 941 : ℝ) * a + (-5000 / 941 : ℝ) * b + (3800 / 941 : ℝ) * m + (-2774 / 941 : ℝ) := by first | assumption | linarith
        have hq2 : 0 ≤ (-1544140 / 8016379 : ℝ) * a + (-8030000 / 1145197 : ℝ) * b + (739100 / 1145197 : ℝ) * m + (8989746 / 8016379 : ℝ) := by first | assumption | linarith
        have hq3 : 0 ≤ (64240 / 8519 : ℝ) * a + (-15000 / 1217 : ℝ) * b + (5700 / 1217 : ℝ) * m + (-55721 / 8519 : ℝ) := by first | assumption | linarith
        exact tetra6 a b m hq0 hq1 hq2 hq3
    ·
      by_cases hs6 : 0 ≤ (6085 / 1449 : ℝ) * a + (475 / 69 : ℝ) * m + (-21347 / 2898 : ℝ)
      ·
        by_cases hs7 : 0 ≤ (6085 / 1449 : ℝ) * a + (-1250 / 69 : ℝ) * b + (-95 / 2898 : ℝ)
        ·
          by_cases hs8 : 0 ≤ (-3890 / 1449 : ℝ) * a + (1250 / 69 : ℝ) * b + (-475 / 69 : ℝ) * m + (3890 / 1449 : ℝ)
          ·
            have hq0 : 0 ≤ (-40 / 7 : ℝ) * a + (40 / 7 : ℝ) := by first | assumption | linarith
            have hq1 : 0 ≤ (6085 / 1449 : ℝ) * a + (475 / 69 : ℝ) * m + (-21347 / 2898 : ℝ) := by first | assumption | linarith
            have hq2 : 0 ≤ (6085 / 1449 : ℝ) * a + (-1250 / 69 : ℝ) * b + (-95 / 2898 : ℝ) := by first | assumption | linarith
            have hq3 : 0 ≤ (-3890 / 1449 : ℝ) * a + (1250 / 69 : ℝ) * b + (-475 / 69 : ℝ) * m + (3890 / 1449 : ℝ) := by first | assumption | linarith
            exact tetra1 a b m hq0 hq1 hq2 hq3
          ·
            by_cases hs10 : 0 ≤ (-20 / 7 : ℝ) * a + (8030000 / 1145197 : ℝ) * b + (-1900 / 941 : ℝ) * m + (17421246 / 8016379 : ℝ)
            ·
              have hq0 : 0 ≤ (-30000 / 1217 : ℝ) * b + (6900 / 1217 : ℝ) := by first | assumption | linarith
              have hq1 : 0 ≤ (5000 / 941 : ℝ) * b + (1900 / 941 : ℝ) * m + (-2024 / 941 : ℝ) := by first | assumption | linarith
              have hq2 : 0 ≤ (-20 / 7 : ℝ) * a + (8030000 / 1145197 : ℝ) * b + (-1900 / 941 : ℝ) * m + (17421246 / 8016379 : ℝ) := by first | assumption | linarith
              have hq3 : 0 ≤ (20 / 7 : ℝ) * a + (15000 / 1217 : ℝ) * b + (-39971 / 8519 : ℝ) := by first | assumption | linarith
              exact tetra2 a b m hq0 hq1 hq2 hq3
            ·
              by_cases hs12 : 0 ≤ (-20 / 7 : ℝ) * a + (15000 / 1217 : ℝ) * b + (190 / 8519 : ℝ)
              ·
                by_cases hs13 : 0 ≤ (-475 / 69 : ℝ) * a + (2500 / 69 : ℝ) * b + (-475 / 69 : ℝ) * m + (125 / 46 : ℝ)
                ·
                  have hq0 : 0 ≤ (-30000 / 1217 : ℝ) * b + (6900 / 1217 : ℝ) := by first | assumption | linarith
                  have hq1 : 0 ≤ (-20 / 7 : ℝ) * a + (15000 / 1217 : ℝ) * b + (190 / 8519 : ℝ) := by first | assumption | linarith
                  have hq2 : 0 ≤ (-475 / 69 : ℝ) * a + (2500 / 69 : ℝ) * b + (-475 / 69 : ℝ) * m + (125 / 46 : ℝ) := by first | assumption | linarith
                  have hq3 : 0 ≤ (4705 / 483 : ℝ) * a + (-2007500 / 83973 : ℝ) * b + (475 / 69 : ℝ) * m + (-2903541 / 391874 : ℝ) := by first | assumption | linarith
                  exact tetra3 a b m hq0 hq1 hq2 hq3
                ·
                  by_cases hs15 : 0 ≤ (-1250 / 69 : ℝ) * b + (-475 / 69 : ℝ) * m + (22 / 3 : ℝ)
                  ·
                    have hq0 : 0 ≤ (11400 / 1217 : ℝ) * m + (-5244 / 1217 : ℝ) := by first | assumption | linarith
                    have hq1 : 0 ≤ (-1250 / 69 : ℝ) * b + (-475 / 69 : ℝ) * m + (22 / 3 : ℝ) := by first | assumption | linarith
                    have hq2 : 0 ≤ (20 / 7 : ℝ) * a + (1250 / 69 : ℝ) * b + (184775 / 83973 : ℝ) * m + (-179819 / 25557 : ℝ) := by first | assumption | linarith
                    have hq3 : 0 ≤ (-20 / 7 : ℝ) * a + (-5700 / 1217 : ℝ) * m + (42694 / 8519 : ℝ) := by first | assumption | linarith
                    exact tetra4 a b m hq0 hq1 hq2 hq3
                  ·
                    by_cases hs17 : 0 ≤ (20 / 7 : ℝ) * a + (-5700 / 1217 : ℝ) * m + (2533 / 8519 : ℝ)
                    ·
                      have hq0 : 0 ≤ (-11400 / 1217 : ℝ) * a + (30000 / 1217 : ℝ) * b + (-11400 / 1217 : ℝ) * m + (11400 / 1217 : ℝ) := by first | assumption | linarith
                      have hq1 : 0 ≤ (15560 / 8519 : ℝ) * a + (-15000 / 1217 : ℝ) * b + (5700 / 1217 : ℝ) * m + (-15560 / 8519 : ℝ) := by first | assumption | linarith
                      have hq2 : 0 ≤ (475 / 69 : ℝ) * a + (-2500 / 69 : ℝ) * b + (475 / 69 : ℝ) * m + (-125 / 46 : ℝ) := by first | assumption | linarith
                      have hq3 : 0 ≤ (386035 / 587811 : ℝ) * a + (2007500 / 83973 : ℝ) * b + (-184775 / 83973 : ℝ) * m + (-1498291 / 391874 : ℝ) := by first | assumption | linarith
                      exact tetra7 a b m hq0 hq1 hq2 hq3
                    ·
                      by_cases hs19 : 0 ≤ (-1544140 / 8016379 : ℝ) * a + (-8030000 / 1145197 : ℝ) * b + (739100 / 1145197 : ℝ) * m + (8989746 / 8016379 : ℝ)
                      ·
                        have hq0 : 0 ≤ (-11400 / 1217 : ℝ) * a + (30000 / 1217 : ℝ) * b + (-11400 / 1217 : ℝ) * m + (11400 / 1217 : ℝ) := by first | assumption | linarith
                        have hq1 : 0 ≤ (1900 / 941 : ℝ) * a + (-5000 / 941 : ℝ) * b + (3800 / 941 : ℝ) * m + (-2774 / 941 : ℝ) := by first | assumption | linarith
                        have hq2 : 0 ≤ (-1544140 / 8016379 : ℝ) * a + (-8030000 / 1145197 : ℝ) * b + (739100 / 1145197 : ℝ) * m + (8989746 / 8016379 : ℝ) := by first | assumption | linarith
                        have hq3 : 0 ≤ (64240 / 8519 : ℝ) * a + (-15000 / 1217 : ℝ) * b + (5700 / 1217 : ℝ) * m + (-55721 / 8519 : ℝ) := by first | assumption | linarith
                        exact tetra6 a b m hq0 hq1 hq2 hq3
                      ·
                        have hq0 : 0 ≤ (-11400 / 1217 : ℝ) * a + (30000 / 1217 : ℝ) * b + (-11400 / 1217 : ℝ) * m + (11400 / 1217 : ℝ) := by first | assumption | linarith
                        have hq1 : 0 ≤ (15560 / 8519 : ℝ) * a + (-15000 / 1217 : ℝ) * b + (5700 / 1217 : ℝ) * m + (-15560 / 8519 : ℝ) := by first | assumption | linarith
                        have hq2 : 0 ≤ (475 / 69 : ℝ) * a + (-2500 / 69 : ℝ) * b + (475 / 69 : ℝ) * m + (-125 / 46 : ℝ) := by first | assumption | linarith
                        have hq3 : 0 ≤ (386035 / 587811 : ℝ) * a + (2007500 / 83973 : ℝ) * b + (-184775 / 83973 : ℝ) * m + (-1498291 / 391874 : ℝ) := by first | assumption | linarith
                        exact tetra7 a b m hq0 hq1 hq2 hq3
              ·
                by_cases hs22 : 0 ≤ (-1250 / 69 : ℝ) * b + (-475 / 69 : ℝ) * m + (22 / 3 : ℝ)
                ·
                  have hq0 : 0 ≤ (-11400 / 1217 : ℝ) * a + (30000 / 1217 : ℝ) * b + (-11400 / 1217 : ℝ) * m + (11400 / 1217 : ℝ) := by first | assumption | linarith
                  have hq1 : 0 ≤ (1900 / 941 : ℝ) * a + (-5000 / 941 : ℝ) * b + (3800 / 941 : ℝ) * m + (-2774 / 941 : ℝ) := by first | assumption | linarith
                  have hq2 : 0 ≤ (-1544140 / 8016379 : ℝ) * a + (-8030000 / 1145197 : ℝ) * b + (739100 / 1145197 : ℝ) * m + (8989746 / 8016379 : ℝ) := by first | assumption | linarith
                  have hq3 : 0 ≤ (64240 / 8519 : ℝ) * a + (-15000 / 1217 : ℝ) * b + (5700 / 1217 : ℝ) * m + (-55721 / 8519 : ℝ) := by first | assumption | linarith
                  exact tetra6 a b m hq0 hq1 hq2 hq3
                ·
                  by_cases hs24 : 0 ≤ (20 / 7 : ℝ) * a + (-5700 / 1217 : ℝ) * m + (2533 / 8519 : ℝ)
                  ·
                    by_cases hs25 : 0 ≤ (-1900 / 941 : ℝ) * a + (5000 / 941 : ℝ) * b + (-3800 / 941 : ℝ) * m + (2774 / 941 : ℝ)
                    ·
                      have hq0 : 0 ≤ (11400 / 1217 : ℝ) * m + (-5244 / 1217 : ℝ) := by first | assumption | linarith
                      have hq1 : 0 ≤ (20 / 7 : ℝ) * a + (-5700 / 1217 : ℝ) * m + (2533 / 8519 : ℝ) := by first | assumption | linarith
                      have hq2 : 0 ≤ (-1900 / 941 : ℝ) * a + (5000 / 941 : ℝ) * b + (-3800 / 941 : ℝ) * m + (2774 / 941 : ℝ) := by first | assumption | linarith
                      have hq3 : 0 ≤ (-5520 / 6587 : ℝ) * a + (-5000 / 941 : ℝ) * b + (-739100 / 1145197 : ℝ) * m + (16543348 / 8016379 : ℝ) := by first | assumption | linarith
                      exact tetra5 a b m hq0 hq1 hq2 hq3
                    ·
                      by_cases hs27 : 0 ≤ (-1544140 / 8016379 : ℝ) * a + (-8030000 / 1145197 : ℝ) * b + (739100 / 1145197 : ℝ) * m + (8989746 / 8016379 : ℝ)
                      ·
                        have hq0 : 0 ≤ (-11400 / 1217 : ℝ) * a + (30000 / 1217 : ℝ) * b + (-11400 / 1217 : ℝ) * m + (11400 / 1217 : ℝ) := by first | assumption | linarith
                        have hq1 : 0 ≤ (1900 / 941 : ℝ) * a + (-5000 / 941 : ℝ) * b + (3800 / 941 : ℝ) * m + (-2774 / 941 : ℝ) := by first | assumption | linarith
                        have hq2 : 0 ≤ (-1544140 / 8016379 : ℝ) * a + (-8030000 / 1145197 : ℝ) * b + (739100 / 1145197 : ℝ) * m + (8989746 / 8016379 : ℝ) := by first | assumption | linarith
                        have hq3 : 0 ≤ (64240 / 8519 : ℝ) * a + (-15000 / 1217 : ℝ) * b + (5700 / 1217 : ℝ) * m + (-55721 / 8519 : ℝ) := by first | assumption | linarith
                        exact tetra6 a b m hq0 hq1 hq2 hq3
                      ·
                        have hq0 : 0 ≤ (-11400 / 1217 : ℝ) * a + (30000 / 1217 : ℝ) * b + (-11400 / 1217 : ℝ) * m + (11400 / 1217 : ℝ) := by first | assumption | linarith
                        have hq1 : 0 ≤ (15560 / 8519 : ℝ) * a + (-15000 / 1217 : ℝ) * b + (5700 / 1217 : ℝ) * m + (-15560 / 8519 : ℝ) := by first | assumption | linarith
                        have hq2 : 0 ≤ (475 / 69 : ℝ) * a + (-2500 / 69 : ℝ) * b + (475 / 69 : ℝ) * m + (-125 / 46 : ℝ) := by first | assumption | linarith
                        have hq3 : 0 ≤ (386035 / 587811 : ℝ) * a + (2007500 / 83973 : ℝ) * b + (-184775 / 83973 : ℝ) * m + (-1498291 / 391874 : ℝ) := by first | assumption | linarith
                        exact tetra7 a b m hq0 hq1 hq2 hq3
                  ·
                    by_cases hs30 : 0 ≤ (-1544140 / 8016379 : ℝ) * a + (-8030000 / 1145197 : ℝ) * b + (739100 / 1145197 : ℝ) * m + (8989746 / 8016379 : ℝ)
                    ·
                      have hq0 : 0 ≤ (-11400 / 1217 : ℝ) * a + (30000 / 1217 : ℝ) * b + (-11400 / 1217 : ℝ) * m + (11400 / 1217 : ℝ) := by first | assumption | linarith
                      have hq1 : 0 ≤ (1900 / 941 : ℝ) * a + (-5000 / 941 : ℝ) * b + (3800 / 941 : ℝ) * m + (-2774 / 941 : ℝ) := by first | assumption | linarith
                      have hq2 : 0 ≤ (-1544140 / 8016379 : ℝ) * a + (-8030000 / 1145197 : ℝ) * b + (739100 / 1145197 : ℝ) * m + (8989746 / 8016379 : ℝ) := by first | assumption | linarith
                      have hq3 : 0 ≤ (64240 / 8519 : ℝ) * a + (-15000 / 1217 : ℝ) * b + (5700 / 1217 : ℝ) * m + (-55721 / 8519 : ℝ) := by first | assumption | linarith
                      exact tetra6 a b m hq0 hq1 hq2 hq3
                    ·
                      have hq0 : 0 ≤ (-11400 / 1217 : ℝ) * a + (30000 / 1217 : ℝ) * b + (-11400 / 1217 : ℝ) * m + (11400 / 1217 : ℝ) := by first | assumption | linarith
                      have hq1 : 0 ≤ (15560 / 8519 : ℝ) * a + (-15000 / 1217 : ℝ) * b + (5700 / 1217 : ℝ) * m + (-15560 / 8519 : ℝ) := by first | assumption | linarith
                      have hq2 : 0 ≤ (475 / 69 : ℝ) * a + (-2500 / 69 : ℝ) * b + (475 / 69 : ℝ) * m + (-125 / 46 : ℝ) := by first | assumption | linarith
                      have hq3 : 0 ≤ (386035 / 587811 : ℝ) * a + (2007500 / 83973 : ℝ) * b + (-184775 / 83973 : ℝ) * m + (-1498291 / 391874 : ℝ) := by first | assumption | linarith
                      exact tetra7 a b m hq0 hq1 hq2 hq3
        ·
          by_cases hs33 : 0 ≤ (-20 / 7 : ℝ) * a + (8030000 / 1145197 : ℝ) * b + (-1900 / 941 : ℝ) * m + (17421246 / 8016379 : ℝ)
          ·
            have hq0 : 0 ≤ (-30000 / 1217 : ℝ) * b + (6900 / 1217 : ℝ) := by first | assumption | linarith
            have hq1 : 0 ≤ (5000 / 941 : ℝ) * b + (1900 / 941 : ℝ) * m + (-2024 / 941 : ℝ) := by first | assumption | linarith
            have hq2 : 0 ≤ (-20 / 7 : ℝ) * a + (8030000 / 1145197 : ℝ) * b + (-1900 / 941 : ℝ) * m + (17421246 / 8016379 : ℝ) := by first | assumption | linarith
            have hq3 : 0 ≤ (20 / 7 : ℝ) * a + (15000 / 1217 : ℝ) * b + (-39971 / 8519 : ℝ) := by first | assumption | linarith
            exact tetra2 a b m hq0 hq1 hq2 hq3
          ·
            by_cases hs35 : 0 ≤ (-475 / 69 : ℝ) * a + (2500 / 69 : ℝ) * b + (-475 / 69 : ℝ) * m + (125 / 46 : ℝ)
            ·
              have hq0 : 0 ≤ (-30000 / 1217 : ℝ) * b + (6900 / 1217 : ℝ) := by first | assumption | linarith
              have hq1 : 0 ≤ (-20 / 7 : ℝ) * a + (15000 / 1217 : ℝ) * b + (190 / 8519 : ℝ) := by first | assumption | linarith
              have hq2 : 0 ≤ (-475 / 69 : ℝ) * a + (2500 / 69 : ℝ) * b + (-475 / 69 : ℝ) * m + (125 / 46 : ℝ) := by first | assumption | linarith
              have hq3 : 0 ≤ (4705 / 483 : ℝ) * a + (-2007500 / 83973 : ℝ) * b + (475 / 69 : ℝ) * m + (-2903541 / 391874 : ℝ) := by first | assumption | linarith
              exact tetra3 a b m hq0 hq1 hq2 hq3
            ·
              by_cases hs37 : 0 ≤ (-1250 / 69 : ℝ) * b + (-475 / 69 : ℝ) * m + (22 / 3 : ℝ)
              ·
                have hq0 : 0 ≤ (11400 / 1217 : ℝ) * m + (-5244 / 1217 : ℝ) := by first | assumption | linarith
                have hq1 : 0 ≤ (-1250 / 69 : ℝ) * b + (-475 / 69 : ℝ) * m + (22 / 3 : ℝ) := by first | assumption | linarith
                have hq2 : 0 ≤ (20 / 7 : ℝ) * a + (1250 / 69 : ℝ) * b + (184775 / 83973 : ℝ) * m + (-179819 / 25557 : ℝ) := by first | assumption | linarith
                have hq3 : 0 ≤ (-20 / 7 : ℝ) * a + (-5700 / 1217 : ℝ) * m + (42694 / 8519 : ℝ) := by first | assumption | linarith
                exact tetra4 a b m hq0 hq1 hq2 hq3
              ·
                by_cases hs39 : 0 ≤ (20 / 7 : ℝ) * a + (-5700 / 1217 : ℝ) * m + (2533 / 8519 : ℝ)
                ·
                  have hq0 : 0 ≤ (-11400 / 1217 : ℝ) * a + (30000 / 1217 : ℝ) * b + (-11400 / 1217 : ℝ) * m + (11400 / 1217 : ℝ) := by first | assumption | linarith
                  have hq1 : 0 ≤ (15560 / 8519 : ℝ) * a + (-15000 / 1217 : ℝ) * b + (5700 / 1217 : ℝ) * m + (-15560 / 8519 : ℝ) := by first | assumption | linarith
                  have hq2 : 0 ≤ (475 / 69 : ℝ) * a + (-2500 / 69 : ℝ) * b + (475 / 69 : ℝ) * m + (-125 / 46 : ℝ) := by first | assumption | linarith
                  have hq3 : 0 ≤ (386035 / 587811 : ℝ) * a + (2007500 / 83973 : ℝ) * b + (-184775 / 83973 : ℝ) * m + (-1498291 / 391874 : ℝ) := by first | assumption | linarith
                  exact tetra7 a b m hq0 hq1 hq2 hq3
                ·
                  by_cases hs41 : 0 ≤ (-1544140 / 8016379 : ℝ) * a + (-8030000 / 1145197 : ℝ) * b + (739100 / 1145197 : ℝ) * m + (8989746 / 8016379 : ℝ)
                  ·
                    have hq0 : 0 ≤ (-11400 / 1217 : ℝ) * a + (30000 / 1217 : ℝ) * b + (-11400 / 1217 : ℝ) * m + (11400 / 1217 : ℝ) := by first | assumption | linarith
                    have hq1 : 0 ≤ (1900 / 941 : ℝ) * a + (-5000 / 941 : ℝ) * b + (3800 / 941 : ℝ) * m + (-2774 / 941 : ℝ) := by first | assumption | linarith
                    have hq2 : 0 ≤ (-1544140 / 8016379 : ℝ) * a + (-8030000 / 1145197 : ℝ) * b + (739100 / 1145197 : ℝ) * m + (8989746 / 8016379 : ℝ) := by first | assumption | linarith
                    have hq3 : 0 ≤ (64240 / 8519 : ℝ) * a + (-15000 / 1217 : ℝ) * b + (5700 / 1217 : ℝ) * m + (-55721 / 8519 : ℝ) := by first | assumption | linarith
                    exact tetra6 a b m hq0 hq1 hq2 hq3
                  ·
                    have hq0 : 0 ≤ (-11400 / 1217 : ℝ) * a + (30000 / 1217 : ℝ) * b + (-11400 / 1217 : ℝ) * m + (11400 / 1217 : ℝ) := by first | assumption | linarith
                    have hq1 : 0 ≤ (15560 / 8519 : ℝ) * a + (-15000 / 1217 : ℝ) * b + (5700 / 1217 : ℝ) * m + (-15560 / 8519 : ℝ) := by first | assumption | linarith
                    have hq2 : 0 ≤ (475 / 69 : ℝ) * a + (-2500 / 69 : ℝ) * b + (475 / 69 : ℝ) * m + (-125 / 46 : ℝ) := by first | assumption | linarith
                    have hq3 : 0 ≤ (386035 / 587811 : ℝ) * a + (2007500 / 83973 : ℝ) * b + (-184775 / 83973 : ℝ) * m + (-1498291 / 391874 : ℝ) := by first | assumption | linarith
                    exact tetra7 a b m hq0 hq1 hq2 hq3
      ·
        have hq0 : 0 ≤ (-30000 / 1217 : ℝ) * b + (6900 / 1217 : ℝ) := by first | assumption | linarith
        have hq1 : 0 ≤ (5000 / 941 : ℝ) * b + (1900 / 941 : ℝ) * m + (-2024 / 941 : ℝ) := by first | assumption | linarith
        have hq2 : 0 ≤ (-20 / 7 : ℝ) * a + (8030000 / 1145197 : ℝ) * b + (-1900 / 941 : ℝ) * m + (17421246 / 8016379 : ℝ) := by first | assumption | linarith
        have hq3 : 0 ≤ (20 / 7 : ℝ) * a + (15000 / 1217 : ℝ) * b + (-39971 / 8519 : ℝ) := by first | assumption | linarith
        exact tetra2 a b m hq0 hq1 hq2 hq3
  ·
    by_cases hs45 : 0 ≤ (6085 / 1449 : ℝ) * a + (475 / 69 : ℝ) * m + (-21347 / 2898 : ℝ)
    ·
      by_cases hs46 : 0 ≤ (6085 / 1449 : ℝ) * a + (-1250 / 69 : ℝ) * b + (-95 / 2898 : ℝ)
      ·
        by_cases hs47 : 0 ≤ (-3890 / 1449 : ℝ) * a + (1250 / 69 : ℝ) * b + (-475 / 69 : ℝ) * m + (3890 / 1449 : ℝ)
        ·
          have hq0 : 0 ≤ (-40 / 7 : ℝ) * a + (40 / 7 : ℝ) := by first | assumption | linarith
          have hq1 : 0 ≤ (6085 / 1449 : ℝ) * a + (475 / 69 : ℝ) * m + (-21347 / 2898 : ℝ) := by first | assumption | linarith
          have hq2 : 0 ≤ (6085 / 1449 : ℝ) * a + (-1250 / 69 : ℝ) * b + (-95 / 2898 : ℝ) := by first | assumption | linarith
          have hq3 : 0 ≤ (-3890 / 1449 : ℝ) * a + (1250 / 69 : ℝ) * b + (-475 / 69 : ℝ) * m + (3890 / 1449 : ℝ) := by first | assumption | linarith
          exact tetra1 a b m hq0 hq1 hq2 hq3
        ·
          by_cases hs49 : 0 ≤ (5000 / 941 : ℝ) * b + (1900 / 941 : ℝ) * m + (-2024 / 941 : ℝ)
          ·
            by_cases hs50 : 0 ≤ (-20 / 7 : ℝ) * a + (8030000 / 1145197 : ℝ) * b + (-1900 / 941 : ℝ) * m + (17421246 / 8016379 : ℝ)
            ·
              have hq0 : 0 ≤ (-30000 / 1217 : ℝ) * b + (6900 / 1217 : ℝ) := by first | assumption | linarith
              have hq1 : 0 ≤ (5000 / 941 : ℝ) * b + (1900 / 941 : ℝ) * m + (-2024 / 941 : ℝ) := by first | assumption | linarith
              have hq2 : 0 ≤ (-20 / 7 : ℝ) * a + (8030000 / 1145197 : ℝ) * b + (-1900 / 941 : ℝ) * m + (17421246 / 8016379 : ℝ) := by first | assumption | linarith
              have hq3 : 0 ≤ (20 / 7 : ℝ) * a + (15000 / 1217 : ℝ) * b + (-39971 / 8519 : ℝ) := by first | assumption | linarith
              exact tetra2 a b m hq0 hq1 hq2 hq3
            ·
              by_cases hs52 : 0 ≤ (-20 / 7 : ℝ) * a + (15000 / 1217 : ℝ) * b + (190 / 8519 : ℝ)
              ·
                have hq0 : 0 ≤ (-11400 / 1217 : ℝ) * a + (30000 / 1217 : ℝ) * b + (-11400 / 1217 : ℝ) * m + (11400 / 1217 : ℝ) := by first | assumption | linarith
                have hq1 : 0 ≤ (15560 / 8519 : ℝ) * a + (-15000 / 1217 : ℝ) * b + (5700 / 1217 : ℝ) * m + (-15560 / 8519 : ℝ) := by first | assumption | linarith
                have hq2 : 0 ≤ (475 / 69 : ℝ) * a + (-2500 / 69 : ℝ) * b + (475 / 69 : ℝ) * m + (-125 / 46 : ℝ) := by first | assumption | linarith
                have hq3 : 0 ≤ (386035 / 587811 : ℝ) * a + (2007500 / 83973 : ℝ) * b + (-184775 / 83973 : ℝ) * m + (-1498291 / 391874 : ℝ) := by first | assumption | linarith
                exact tetra7 a b m hq0 hq1 hq2 hq3
              ·
                by_cases hs54 : 0 ≤ (-1250 / 69 : ℝ) * b + (-475 / 69 : ℝ) * m + (22 / 3 : ℝ)
                ·
                  by_cases hs55 : 0 ≤ (-20 / 7 : ℝ) * a + (-5700 / 1217 : ℝ) * m + (42694 / 8519 : ℝ)
                  ·
                    have hq0 : 0 ≤ (11400 / 1217 : ℝ) * m + (-5244 / 1217 : ℝ) := by first | assumption | linarith
                    have hq1 : 0 ≤ (-1250 / 69 : ℝ) * b + (-475 / 69 : ℝ) * m + (22 / 3 : ℝ) := by first | assumption | linarith
                    have hq2 : 0 ≤ (20 / 7 : ℝ) * a + (1250 / 69 : ℝ) * b + (184775 / 83973 : ℝ) * m + (-179819 / 25557 : ℝ) := by first | assumption | linarith
                    have hq3 : 0 ≤ (-20 / 7 : ℝ) * a + (-5700 / 1217 : ℝ) * m + (42694 / 8519 : ℝ) := by first | assumption | linarith
                    exact tetra4 a b m hq0 hq1 hq2 hq3
                  ·
                    by_cases hs57 : 0 ≤ (-1900 / 941 : ℝ) * a + (5000 / 941 : ℝ) * b + (-3800 / 941 : ℝ) * m + (2774 / 941 : ℝ)
                    ·
                      have hq0 : 0 ≤ (11400 / 1217 : ℝ) * m + (-5244 / 1217 : ℝ) := by first | assumption | linarith
                      have hq1 : 0 ≤ (20 / 7 : ℝ) * a + (-5700 / 1217 : ℝ) * m + (2533 / 8519 : ℝ) := by first | assumption | linarith
                      have hq2 : 0 ≤ (-1900 / 941 : ℝ) * a + (5000 / 941 : ℝ) * b + (-3800 / 941 : ℝ) * m + (2774 / 941 : ℝ) := by first | assumption | linarith
                      have hq3 : 0 ≤ (-5520 / 6587 : ℝ) * a + (-5000 / 941 : ℝ) * b + (-739100 / 1145197 : ℝ) * m + (16543348 / 8016379 : ℝ) := by first | assumption | linarith
                      exact tetra5 a b m hq0 hq1 hq2 hq3
                    ·
                      by_cases hs59 : 0 ≤ (-1544140 / 8016379 : ℝ) * a + (-8030000 / 1145197 : ℝ) * b + (739100 / 1145197 : ℝ) * m + (8989746 / 8016379 : ℝ)
                      ·
                        have hq0 : 0 ≤ (-11400 / 1217 : ℝ) * a + (30000 / 1217 : ℝ) * b + (-11400 / 1217 : ℝ) * m + (11400 / 1217 : ℝ) := by first | assumption | linarith
                        have hq1 : 0 ≤ (1900 / 941 : ℝ) * a + (-5000 / 941 : ℝ) * b + (3800 / 941 : ℝ) * m + (-2774 / 941 : ℝ) := by first | assumption | linarith
                        have hq2 : 0 ≤ (-1544140 / 8016379 : ℝ) * a + (-8030000 / 1145197 : ℝ) * b + (739100 / 1145197 : ℝ) * m + (8989746 / 8016379 : ℝ) := by first | assumption | linarith
                        have hq3 : 0 ≤ (64240 / 8519 : ℝ) * a + (-15000 / 1217 : ℝ) * b + (5700 / 1217 : ℝ) * m + (-55721 / 8519 : ℝ) := by first | assumption | linarith
                        exact tetra6 a b m hq0 hq1 hq2 hq3
                      ·
                        have hq0 : 0 ≤ (-11400 / 1217 : ℝ) * a + (30000 / 1217 : ℝ) * b + (-11400 / 1217 : ℝ) * m + (11400 / 1217 : ℝ) := by first | assumption | linarith
                        have hq1 : 0 ≤ (15560 / 8519 : ℝ) * a + (-15000 / 1217 : ℝ) * b + (5700 / 1217 : ℝ) * m + (-15560 / 8519 : ℝ) := by first | assumption | linarith
                        have hq2 : 0 ≤ (475 / 69 : ℝ) * a + (-2500 / 69 : ℝ) * b + (475 / 69 : ℝ) * m + (-125 / 46 : ℝ) := by first | assumption | linarith
                        have hq3 : 0 ≤ (386035 / 587811 : ℝ) * a + (2007500 / 83973 : ℝ) * b + (-184775 / 83973 : ℝ) * m + (-1498291 / 391874 : ℝ) := by first | assumption | linarith
                        exact tetra7 a b m hq0 hq1 hq2 hq3
                ·
                  by_cases hs62 : 0 ≤ (-1900 / 941 : ℝ) * a + (5000 / 941 : ℝ) * b + (-3800 / 941 : ℝ) * m + (2774 / 941 : ℝ)
                  ·
                    have hq0 : 0 ≤ (11400 / 1217 : ℝ) * m + (-5244 / 1217 : ℝ) := by first | assumption | linarith
                    have hq1 : 0 ≤ (20 / 7 : ℝ) * a + (-5700 / 1217 : ℝ) * m + (2533 / 8519 : ℝ) := by first | assumption | linarith
                    have hq2 : 0 ≤ (-1900 / 941 : ℝ) * a + (5000 / 941 : ℝ) * b + (-3800 / 941 : ℝ) * m + (2774 / 941 : ℝ) := by first | assumption | linarith
                    have hq3 : 0 ≤ (-5520 / 6587 : ℝ) * a + (-5000 / 941 : ℝ) * b + (-739100 / 1145197 : ℝ) * m + (16543348 / 8016379 : ℝ) := by first | assumption | linarith
                    exact tetra5 a b m hq0 hq1 hq2 hq3
                  ·
                    by_cases hs64 : 0 ≤ (-1544140 / 8016379 : ℝ) * a + (-8030000 / 1145197 : ℝ) * b + (739100 / 1145197 : ℝ) * m + (8989746 / 8016379 : ℝ)
                    ·
                      have hq0 : 0 ≤ (-11400 / 1217 : ℝ) * a + (30000 / 1217 : ℝ) * b + (-11400 / 1217 : ℝ) * m + (11400 / 1217 : ℝ) := by first | assumption | linarith
                      have hq1 : 0 ≤ (1900 / 941 : ℝ) * a + (-5000 / 941 : ℝ) * b + (3800 / 941 : ℝ) * m + (-2774 / 941 : ℝ) := by first | assumption | linarith
                      have hq2 : 0 ≤ (-1544140 / 8016379 : ℝ) * a + (-8030000 / 1145197 : ℝ) * b + (739100 / 1145197 : ℝ) * m + (8989746 / 8016379 : ℝ) := by first | assumption | linarith
                      have hq3 : 0 ≤ (64240 / 8519 : ℝ) * a + (-15000 / 1217 : ℝ) * b + (5700 / 1217 : ℝ) * m + (-55721 / 8519 : ℝ) := by first | assumption | linarith
                      exact tetra6 a b m hq0 hq1 hq2 hq3
                    ·
                      have hq0 : 0 ≤ (-11400 / 1217 : ℝ) * a + (30000 / 1217 : ℝ) * b + (-11400 / 1217 : ℝ) * m + (11400 / 1217 : ℝ) := by first | assumption | linarith
                      have hq1 : 0 ≤ (15560 / 8519 : ℝ) * a + (-15000 / 1217 : ℝ) * b + (5700 / 1217 : ℝ) * m + (-15560 / 8519 : ℝ) := by first | assumption | linarith
                      have hq2 : 0 ≤ (475 / 69 : ℝ) * a + (-2500 / 69 : ℝ) * b + (475 / 69 : ℝ) * m + (-125 / 46 : ℝ) := by first | assumption | linarith
                      have hq3 : 0 ≤ (386035 / 587811 : ℝ) * a + (2007500 / 83973 : ℝ) * b + (-184775 / 83973 : ℝ) * m + (-1498291 / 391874 : ℝ) := by first | assumption | linarith
                      exact tetra7 a b m hq0 hq1 hq2 hq3
          ·
            by_cases hs67 : 0 ≤ (-20 / 7 : ℝ) * a + (15000 / 1217 : ℝ) * b + (190 / 8519 : ℝ)
            ·
              have hq0 : 0 ≤ (-30000 / 1217 : ℝ) * b + (6900 / 1217 : ℝ) := by first | assumption | linarith
              have hq1 : 0 ≤ (-20 / 7 : ℝ) * a + (15000 / 1217 : ℝ) * b + (190 / 8519 : ℝ) := by first | assumption | linarith
              have hq2 : 0 ≤ (-475 / 69 : ℝ) * a + (2500 / 69 : ℝ) * b + (-475 / 69 : ℝ) * m + (125 / 46 : ℝ) := by first | assumption | linarith
              have hq3 : 0 ≤ (4705 / 483 : ℝ) * a + (-2007500 / 83973 : ℝ) * b + (475 / 69 : ℝ) * m + (-2903541 / 391874 : ℝ) := by first | assumption | linarith
              exact tetra3 a b m hq0 hq1 hq2 hq3
            ·
              by_cases hs69 : 0 ≤ (20 / 7 : ℝ) * a + (1250 / 69 : ℝ) * b + (184775 / 83973 : ℝ) * m + (-179819 / 25557 : ℝ)
              ·
                by_cases hs70 : 0 ≤ (-20 / 7 : ℝ) * a + (-5700 / 1217 : ℝ) * m + (42694 / 8519 : ℝ)
                ·
                  have hq0 : 0 ≤ (11400 / 1217 : ℝ) * m + (-5244 / 1217 : ℝ) := by first | assumption | linarith
                  have hq1 : 0 ≤ (-1250 / 69 : ℝ) * b + (-475 / 69 : ℝ) * m + (22 / 3 : ℝ) := by first | assumption | linarith
                  have hq2 : 0 ≤ (20 / 7 : ℝ) * a + (1250 / 69 : ℝ) * b + (184775 / 83973 : ℝ) * m + (-179819 / 25557 : ℝ) := by first | assumption | linarith
                  have hq3 : 0 ≤ (-20 / 7 : ℝ) * a + (-5700 / 1217 : ℝ) * m + (42694 / 8519 : ℝ) := by first | assumption | linarith
                  exact tetra4 a b m hq0 hq1 hq2 hq3
                ·
                  by_cases hs72 : 0 ≤ (-1900 / 941 : ℝ) * a + (5000 / 941 : ℝ) * b + (-3800 / 941 : ℝ) * m + (2774 / 941 : ℝ)
                  ·
                    have hq0 : 0 ≤ (11400 / 1217 : ℝ) * m + (-5244 / 1217 : ℝ) := by first | assumption | linarith
                    have hq1 : 0 ≤ (20 / 7 : ℝ) * a + (-5700 / 1217 : ℝ) * m + (2533 / 8519 : ℝ) := by first | assumption | linarith
                    have hq2 : 0 ≤ (-1900 / 941 : ℝ) * a + (5000 / 941 : ℝ) * b + (-3800 / 941 : ℝ) * m + (2774 / 941 : ℝ) := by first | assumption | linarith
                    have hq3 : 0 ≤ (-5520 / 6587 : ℝ) * a + (-5000 / 941 : ℝ) * b + (-739100 / 1145197 : ℝ) * m + (16543348 / 8016379 : ℝ) := by first | assumption | linarith
                    exact tetra5 a b m hq0 hq1 hq2 hq3
                  ·
                    by_cases hs74 : 0 ≤ (-1544140 / 8016379 : ℝ) * a + (-8030000 / 1145197 : ℝ) * b + (739100 / 1145197 : ℝ) * m + (8989746 / 8016379 : ℝ)
                    ·
                      have hq0 : 0 ≤ (-11400 / 1217 : ℝ) * a + (30000 / 1217 : ℝ) * b + (-11400 / 1217 : ℝ) * m + (11400 / 1217 : ℝ) := by first | assumption | linarith
                      have hq1 : 0 ≤ (1900 / 941 : ℝ) * a + (-5000 / 941 : ℝ) * b + (3800 / 941 : ℝ) * m + (-2774 / 941 : ℝ) := by first | assumption | linarith
                      have hq2 : 0 ≤ (-1544140 / 8016379 : ℝ) * a + (-8030000 / 1145197 : ℝ) * b + (739100 / 1145197 : ℝ) * m + (8989746 / 8016379 : ℝ) := by first | assumption | linarith
                      have hq3 : 0 ≤ (64240 / 8519 : ℝ) * a + (-15000 / 1217 : ℝ) * b + (5700 / 1217 : ℝ) * m + (-55721 / 8519 : ℝ) := by first | assumption | linarith
                      exact tetra6 a b m hq0 hq1 hq2 hq3
                    ·
                      have hq0 : 0 ≤ (-11400 / 1217 : ℝ) * a + (30000 / 1217 : ℝ) * b + (-11400 / 1217 : ℝ) * m + (11400 / 1217 : ℝ) := by first | assumption | linarith
                      have hq1 : 0 ≤ (15560 / 8519 : ℝ) * a + (-15000 / 1217 : ℝ) * b + (5700 / 1217 : ℝ) * m + (-15560 / 8519 : ℝ) := by first | assumption | linarith
                      have hq2 : 0 ≤ (475 / 69 : ℝ) * a + (-2500 / 69 : ℝ) * b + (475 / 69 : ℝ) * m + (-125 / 46 : ℝ) := by first | assumption | linarith
                      have hq3 : 0 ≤ (386035 / 587811 : ℝ) * a + (2007500 / 83973 : ℝ) * b + (-184775 / 83973 : ℝ) * m + (-1498291 / 391874 : ℝ) := by first | assumption | linarith
                      exact tetra7 a b m hq0 hq1 hq2 hq3
              ·
                have hq0 : 0 ≤ (-11400 / 1217 : ℝ) * a + (30000 / 1217 : ℝ) * b + (-11400 / 1217 : ℝ) * m + (11400 / 1217 : ℝ) := by first | assumption | linarith
                have hq1 : 0 ≤ (1900 / 941 : ℝ) * a + (-5000 / 941 : ℝ) * b + (3800 / 941 : ℝ) * m + (-2774 / 941 : ℝ) := by first | assumption | linarith
                have hq2 : 0 ≤ (-1544140 / 8016379 : ℝ) * a + (-8030000 / 1145197 : ℝ) * b + (739100 / 1145197 : ℝ) * m + (8989746 / 8016379 : ℝ) := by first | assumption | linarith
                have hq3 : 0 ≤ (64240 / 8519 : ℝ) * a + (-15000 / 1217 : ℝ) * b + (5700 / 1217 : ℝ) * m + (-55721 / 8519 : ℝ) := by first | assumption | linarith
                exact tetra6 a b m hq0 hq1 hq2 hq3
      ·
        by_cases hs78 : 0 ≤ (-20 / 7 : ℝ) * a + (8030000 / 1145197 : ℝ) * b + (-1900 / 941 : ℝ) * m + (17421246 / 8016379 : ℝ)
        ·
          have hq0 : 0 ≤ (-30000 / 1217 : ℝ) * b + (6900 / 1217 : ℝ) := by first | assumption | linarith
          have hq1 : 0 ≤ (5000 / 941 : ℝ) * b + (1900 / 941 : ℝ) * m + (-2024 / 941 : ℝ) := by first | assumption | linarith
          have hq2 : 0 ≤ (-20 / 7 : ℝ) * a + (8030000 / 1145197 : ℝ) * b + (-1900 / 941 : ℝ) * m + (17421246 / 8016379 : ℝ) := by first | assumption | linarith
          have hq3 : 0 ≤ (20 / 7 : ℝ) * a + (15000 / 1217 : ℝ) * b + (-39971 / 8519 : ℝ) := by first | assumption | linarith
          exact tetra2 a b m hq0 hq1 hq2 hq3
        ·
          by_cases hs80 : 0 ≤ (-475 / 69 : ℝ) * a + (2500 / 69 : ℝ) * b + (-475 / 69 : ℝ) * m + (125 / 46 : ℝ)
          ·
            have hq0 : 0 ≤ (-30000 / 1217 : ℝ) * b + (6900 / 1217 : ℝ) := by first | assumption | linarith
            have hq1 : 0 ≤ (-20 / 7 : ℝ) * a + (15000 / 1217 : ℝ) * b + (190 / 8519 : ℝ) := by first | assumption | linarith
            have hq2 : 0 ≤ (-475 / 69 : ℝ) * a + (2500 / 69 : ℝ) * b + (-475 / 69 : ℝ) * m + (125 / 46 : ℝ) := by first | assumption | linarith
            have hq3 : 0 ≤ (4705 / 483 : ℝ) * a + (-2007500 / 83973 : ℝ) * b + (475 / 69 : ℝ) * m + (-2903541 / 391874 : ℝ) := by first | assumption | linarith
            exact tetra3 a b m hq0 hq1 hq2 hq3
          ·
            have hq0 : 0 ≤ (-11400 / 1217 : ℝ) * a + (30000 / 1217 : ℝ) * b + (-11400 / 1217 : ℝ) * m + (11400 / 1217 : ℝ) := by first | assumption | linarith
            have hq1 : 0 ≤ (15560 / 8519 : ℝ) * a + (-15000 / 1217 : ℝ) * b + (5700 / 1217 : ℝ) * m + (-15560 / 8519 : ℝ) := by first | assumption | linarith
            have hq2 : 0 ≤ (475 / 69 : ℝ) * a + (-2500 / 69 : ℝ) * b + (475 / 69 : ℝ) * m + (-125 / 46 : ℝ) := by first | assumption | linarith
            have hq3 : 0 ≤ (386035 / 587811 : ℝ) * a + (2007500 / 83973 : ℝ) * b + (-184775 / 83973 : ℝ) * m + (-1498291 / 391874 : ℝ) := by first | assumption | linarith
            exact tetra7 a b m hq0 hq1 hq2 hq3
    ·
      by_cases hs83 : 0 ≤ (5000 / 941 : ℝ) * b + (1900 / 941 : ℝ) * m + (-2024 / 941 : ℝ)
      ·
        have hq0 : 0 ≤ (-30000 / 1217 : ℝ) * b + (6900 / 1217 : ℝ) := by first | assumption | linarith
        have hq1 : 0 ≤ (5000 / 941 : ℝ) * b + (1900 / 941 : ℝ) * m + (-2024 / 941 : ℝ) := by first | assumption | linarith
        have hq2 : 0 ≤ (-20 / 7 : ℝ) * a + (8030000 / 1145197 : ℝ) * b + (-1900 / 941 : ℝ) * m + (17421246 / 8016379 : ℝ) := by first | assumption | linarith
        have hq3 : 0 ≤ (20 / 7 : ℝ) * a + (15000 / 1217 : ℝ) * b + (-39971 / 8519 : ℝ) := by first | assumption | linarith
        exact tetra2 a b m hq0 hq1 hq2 hq3
      ·
        by_cases hs85 : 0 ≤ (-20 / 7 : ℝ) * a + (15000 / 1217 : ℝ) * b + (190 / 8519 : ℝ)
        ·
          by_cases hs86 : 0 ≤ (4705 / 483 : ℝ) * a + (-2007500 / 83973 : ℝ) * b + (475 / 69 : ℝ) * m + (-2903541 / 391874 : ℝ)
          ·
            have hq0 : 0 ≤ (-30000 / 1217 : ℝ) * b + (6900 / 1217 : ℝ) := by first | assumption | linarith
            have hq1 : 0 ≤ (-20 / 7 : ℝ) * a + (15000 / 1217 : ℝ) * b + (190 / 8519 : ℝ) := by first | assumption | linarith
            have hq2 : 0 ≤ (-475 / 69 : ℝ) * a + (2500 / 69 : ℝ) * b + (-475 / 69 : ℝ) * m + (125 / 46 : ℝ) := by first | assumption | linarith
            have hq3 : 0 ≤ (4705 / 483 : ℝ) * a + (-2007500 / 83973 : ℝ) * b + (475 / 69 : ℝ) * m + (-2903541 / 391874 : ℝ) := by first | assumption | linarith
            exact tetra3 a b m hq0 hq1 hq2 hq3
          ·
            by_cases hs88 : 0 ≤ (20 / 7 : ℝ) * a + (1250 / 69 : ℝ) * b + (184775 / 83973 : ℝ) * m + (-179819 / 25557 : ℝ)
            ·
              have hq0 : 0 ≤ (11400 / 1217 : ℝ) * m + (-5244 / 1217 : ℝ) := by first | assumption | linarith
              have hq1 : 0 ≤ (-1250 / 69 : ℝ) * b + (-475 / 69 : ℝ) * m + (22 / 3 : ℝ) := by first | assumption | linarith
              have hq2 : 0 ≤ (20 / 7 : ℝ) * a + (1250 / 69 : ℝ) * b + (184775 / 83973 : ℝ) * m + (-179819 / 25557 : ℝ) := by first | assumption | linarith
              have hq3 : 0 ≤ (-20 / 7 : ℝ) * a + (-5700 / 1217 : ℝ) * m + (42694 / 8519 : ℝ) := by first | assumption | linarith
              exact tetra4 a b m hq0 hq1 hq2 hq3
            ·
              have hq0 : 0 ≤ (11400 / 1217 : ℝ) * m + (-5244 / 1217 : ℝ) := by first | assumption | linarith
              have hq1 : 0 ≤ (20 / 7 : ℝ) * a + (-5700 / 1217 : ℝ) * m + (2533 / 8519 : ℝ) := by first | assumption | linarith
              have hq2 : 0 ≤ (-1900 / 941 : ℝ) * a + (5000 / 941 : ℝ) * b + (-3800 / 941 : ℝ) * m + (2774 / 941 : ℝ) := by first | assumption | linarith
              have hq3 : 0 ≤ (-5520 / 6587 : ℝ) * a + (-5000 / 941 : ℝ) * b + (-739100 / 1145197 : ℝ) * m + (16543348 / 8016379 : ℝ) := by first | assumption | linarith
              exact tetra5 a b m hq0 hq1 hq2 hq3
        ·
          by_cases hs91 : 0 ≤ (20 / 7 : ℝ) * a + (1250 / 69 : ℝ) * b + (184775 / 83973 : ℝ) * m + (-179819 / 25557 : ℝ)
          ·
            have hq0 : 0 ≤ (11400 / 1217 : ℝ) * m + (-5244 / 1217 : ℝ) := by first | assumption | linarith
            have hq1 : 0 ≤ (-1250 / 69 : ℝ) * b + (-475 / 69 : ℝ) * m + (22 / 3 : ℝ) := by first | assumption | linarith
            have hq2 : 0 ≤ (20 / 7 : ℝ) * a + (1250 / 69 : ℝ) * b + (184775 / 83973 : ℝ) * m + (-179819 / 25557 : ℝ) := by first | assumption | linarith
            have hq3 : 0 ≤ (-20 / 7 : ℝ) * a + (-5700 / 1217 : ℝ) * m + (42694 / 8519 : ℝ) := by first | assumption | linarith
            exact tetra4 a b m hq0 hq1 hq2 hq3
          ·
            by_cases hs93 : 0 ≤ (-1900 / 941 : ℝ) * a + (5000 / 941 : ℝ) * b + (-3800 / 941 : ℝ) * m + (2774 / 941 : ℝ)
            ·
              have hq0 : 0 ≤ (11400 / 1217 : ℝ) * m + (-5244 / 1217 : ℝ) := by first | assumption | linarith
              have hq1 : 0 ≤ (20 / 7 : ℝ) * a + (-5700 / 1217 : ℝ) * m + (2533 / 8519 : ℝ) := by first | assumption | linarith
              have hq2 : 0 ≤ (-1900 / 941 : ℝ) * a + (5000 / 941 : ℝ) * b + (-3800 / 941 : ℝ) * m + (2774 / 941 : ℝ) := by first | assumption | linarith
              have hq3 : 0 ≤ (-5520 / 6587 : ℝ) * a + (-5000 / 941 : ℝ) * b + (-739100 / 1145197 : ℝ) * m + (16543348 / 8016379 : ℝ) := by first | assumption | linarith
              exact tetra5 a b m hq0 hq1 hq2 hq3
            ·
              have hq0 : 0 ≤ (-11400 / 1217 : ℝ) * a + (30000 / 1217 : ℝ) * b + (-11400 / 1217 : ℝ) * m + (11400 / 1217 : ℝ) := by first | assumption | linarith
              have hq1 : 0 ≤ (1900 / 941 : ℝ) * a + (-5000 / 941 : ℝ) * b + (3800 / 941 : ℝ) * m + (-2774 / 941 : ℝ) := by first | assumption | linarith
              have hq2 : 0 ≤ (-1544140 / 8016379 : ℝ) * a + (-8030000 / 1145197 : ℝ) * b + (739100 / 1145197 : ℝ) * m + (8989746 / 8016379 : ℝ) := by first | assumption | linarith
              have hq3 : 0 ≤ (64240 / 8519 : ℝ) * a + (-15000 / 1217 : ℝ) * b + (5700 / 1217 : ℝ) * m + (-55721 / 8519 : ℝ) := by first | assumption | linarith
              exact tetra6 a b m hq0 hq1 hq2 hq3
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainGeometryFinal.LowCell18
