-- Prove2me | solution 1 for HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainGeometryFinal.PeaksCell3.coverage
-- status  : ACCEPTED   (prove)
-- author  : @savarin
-- created : 2026-12-18T04:57:50.237675+00:00
-- url     : https://prove2.me/submissions/dcde4dcd-8024-475c-bc2e-4b6ae65630f7

import Definitions.hex_1e.hex_4a.Def_HlawkaDiagonal_v1_Data_FinalSupport_AboveExponent_Checks_MainGeometryFinal_PeaksCell3Final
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

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainGeometryFinal.PeaksCell3

set_option maxHeartbeats 0 in
private theorem tetra0 (a b m : ℝ)
    (hq0 : 0 ≤ (20 / 3 : ℝ) * a + (-14 / 3 : ℝ))
    (hq1 : 0 ≤ (-10 / 3 : ℝ) * a + (25 / 8 : ℝ) * b + (55 / 48 : ℝ))
    (hq2 : 0 ≤ (-25 / 8 : ℝ) * b + (5 / 2 : ℝ) * m + (-5 / 16 : ℝ))
    (hq3 : 0 ≤ (-10 / 3 : ℝ) * a + (-5 / 2 : ℝ) * m + (29 / 6 : ℝ))
    : ∃ w : Fin 8 → ℝ, (∀ i, 0 ≤ w i) ∧ (∑ i, w i) = 1 ∧
      (∑ i, w i * vertices i 0) = a ∧ (∑ i, w i * vertices i 1) = b ∧
      (∑ i, w i * vertices i 2) = m := by
  simp only [vertices]
  refine ⟨![(-5 / 2 : ℝ) * a + (-5 / 2 : ℝ) * m + (17 / 4 : ℝ), (5 / 6 : ℝ) * a + (-25 / 8 : ℝ) * b + (5 / 2 : ℝ) * m + (-43 / 48 : ℝ), (5 / 6 : ℝ) * a + (-7 / 12 : ℝ), (-5 / 2 : ℝ) * a + (25 / 8 : ℝ) * b + (9 / 16 : ℝ), (5 / 6 : ℝ) * a + (-7 / 12 : ℝ), (5 / 6 : ℝ) * a + (-7 / 12 : ℝ), (5 / 6 : ℝ) * a + (-7 / 12 : ℝ), (5 / 6 : ℝ) * a + (-7 / 12 : ℝ)], ?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i <;> simp only [Matrix.cons_val_zero', Matrix.cons_val_succ', Matrix.cons_val_fin_one] <;> linarith only [hq0, hq1, hq2, hq3]
  · norm_num [Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four, Matrix.head_cons, Matrix.tail_cons, Fin.sum_univ_succ, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] <;> ring
  · norm_num [Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four, Matrix.head_cons, Matrix.tail_cons, Fin.sum_univ_succ, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] <;> ring
  · norm_num [Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four, Matrix.head_cons, Matrix.tail_cons, Fin.sum_univ_succ, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] <;> ring
  · norm_num [Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four, Matrix.head_cons, Matrix.tail_cons, Fin.sum_univ_succ, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] <;> ring
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainGeometryFinal.PeaksCell3

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainGeometryFinal.PeaksCell3

set_option maxHeartbeats 0 in
private theorem tetra1 (a b m : ℝ)
    (hq0 : 0 ≤ (20 / 3 : ℝ) * a + (-14 / 3 : ℝ))
    (hq1 : 0 ≤ (-10 / 3 : ℝ) * a + (5 / 2 : ℝ) * m + (5 / 6 : ℝ))
    (hq2 : 0 ≤ (-10 / 3 : ℝ) * a + (-25 / 8 : ℝ) * b + (217 / 48 : ℝ))
    (hq3 : 0 ≤ (25 / 8 : ℝ) * b + (-5 / 2 : ℝ) * m + (5 / 16 : ℝ))
    : ∃ w : Fin 8 → ℝ, (∀ i, 0 ≤ w i) ∧ (∑ i, w i) = 1 ∧
      (∑ i, w i * vertices i 0) = a ∧ (∑ i, w i * vertices i 1) = b ∧
      (∑ i, w i * vertices i 2) = m := by
  simp only [vertices]
  refine ⟨![(-5 / 2 : ℝ) * a + (-25 / 8 : ℝ) * b + (63 / 16 : ℝ), (5 / 6 : ℝ) * a + (-7 / 12 : ℝ), (5 / 6 : ℝ) * a + (25 / 8 : ℝ) * b + (-5 / 2 : ℝ) * m + (-13 / 48 : ℝ), (-5 / 2 : ℝ) * a + (5 / 2 : ℝ) * m + (1 / 4 : ℝ), (5 / 6 : ℝ) * a + (-7 / 12 : ℝ), (5 / 6 : ℝ) * a + (-7 / 12 : ℝ), (5 / 6 : ℝ) * a + (-7 / 12 : ℝ), (5 / 6 : ℝ) * a + (-7 / 12 : ℝ)], ?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i <;> simp only [Matrix.cons_val_zero', Matrix.cons_val_succ', Matrix.cons_val_fin_one] <;> linarith only [hq0, hq1, hq2, hq3]
  · norm_num [Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four, Matrix.head_cons, Matrix.tail_cons, Fin.sum_univ_succ, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] <;> ring
  · norm_num [Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four, Matrix.head_cons, Matrix.tail_cons, Fin.sum_univ_succ, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] <;> ring
  · norm_num [Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four, Matrix.head_cons, Matrix.tail_cons, Fin.sum_univ_succ, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] <;> ring
  · norm_num [Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four, Matrix.head_cons, Matrix.tail_cons, Fin.sum_univ_succ, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] <;> ring
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainGeometryFinal.PeaksCell3

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainGeometryFinal.PeaksCell3

set_option maxHeartbeats 0 in
private theorem tetra2 (a b m : ℝ)
    (hq0 : 0 ≤ (-20 / 3 : ℝ) * a + (20 / 3 : ℝ))
    (hq1 : 0 ≤ (10 / 3 : ℝ) * a + (25 / 8 : ℝ) * b + (-217 / 48 : ℝ))
    (hq2 : 0 ≤ (-25 / 8 : ℝ) * b + (5 / 2 : ℝ) * m + (-5 / 16 : ℝ))
    (hq3 : 0 ≤ (10 / 3 : ℝ) * a + (-5 / 2 : ℝ) * m + (-5 / 6 : ℝ))
    : ∃ w : Fin 8 → ℝ, (∀ i, 0 ≤ w i) ∧ (∑ i, w i) = 1 ∧
      (∑ i, w i * vertices i 0) = a ∧ (∑ i, w i * vertices i 1) = b ∧
      (∑ i, w i * vertices i 2) = m := by
  simp only [vertices]
  refine ⟨![(-5 / 6 : ℝ) * a + (5 / 6 : ℝ), (-5 / 6 : ℝ) * a + (5 / 6 : ℝ), (-5 / 6 : ℝ) * a + (5 / 6 : ℝ), (-5 / 6 : ℝ) * a + (5 / 6 : ℝ), (5 / 2 : ℝ) * a + (-5 / 2 : ℝ) * m + (0 : ℝ), (-5 / 6 : ℝ) * a + (-25 / 8 : ℝ) * b + (5 / 2 : ℝ) * m + (25 / 48 : ℝ), (-5 / 6 : ℝ) * a + (5 / 6 : ℝ), (5 / 2 : ℝ) * a + (25 / 8 : ℝ) * b + (-59 / 16 : ℝ)], ?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i <;> simp only [Matrix.cons_val_zero', Matrix.cons_val_succ', Matrix.cons_val_fin_one] <;> linarith only [hq0, hq1, hq2, hq3]
  · norm_num [Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four, Matrix.head_cons, Matrix.tail_cons, Fin.sum_univ_succ, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] <;> ring
  · norm_num [Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four, Matrix.head_cons, Matrix.tail_cons, Fin.sum_univ_succ, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] <;> ring
  · norm_num [Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four, Matrix.head_cons, Matrix.tail_cons, Fin.sum_univ_succ, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] <;> ring
  · norm_num [Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four, Matrix.head_cons, Matrix.tail_cons, Fin.sum_univ_succ, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] <;> ring
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainGeometryFinal.PeaksCell3

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainGeometryFinal.PeaksCell3

set_option maxHeartbeats 0 in
private theorem tetra3 (a b m : ℝ)
    (hq0 : 0 ≤ (-20 / 3 : ℝ) * a + (20 / 3 : ℝ))
    (hq1 : 0 ≤ (10 / 3 : ℝ) * a + (5 / 2 : ℝ) * m + (-29 / 6 : ℝ))
    (hq2 : 0 ≤ (10 / 3 : ℝ) * a + (-25 / 8 : ℝ) * b + (-55 / 48 : ℝ))
    (hq3 : 0 ≤ (25 / 8 : ℝ) * b + (-5 / 2 : ℝ) * m + (5 / 16 : ℝ))
    : ∃ w : Fin 8 → ℝ, (∀ i, 0 ≤ w i) ∧ (∑ i, w i) = 1 ∧
      (∑ i, w i * vertices i 0) = a ∧ (∑ i, w i * vertices i 1) = b ∧
      (∑ i, w i * vertices i 2) = m := by
  simp only [vertices]
  refine ⟨![(-5 / 6 : ℝ) * a + (5 / 6 : ℝ), (-5 / 6 : ℝ) * a + (5 / 6 : ℝ), (-5 / 6 : ℝ) * a + (5 / 6 : ℝ), (-5 / 6 : ℝ) * a + (5 / 6 : ℝ), (5 / 2 : ℝ) * a + (-25 / 8 : ℝ) * b + (-5 / 16 : ℝ), (-5 / 6 : ℝ) * a + (5 / 6 : ℝ), (-5 / 6 : ℝ) * a + (25 / 8 : ℝ) * b + (-5 / 2 : ℝ) * m + (55 / 48 : ℝ), (5 / 2 : ℝ) * a + (5 / 2 : ℝ) * m + (-4 : ℝ)], ?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i <;> simp only [Matrix.cons_val_zero', Matrix.cons_val_succ', Matrix.cons_val_fin_one] <;> linarith only [hq0, hq1, hq2, hq3]
  · norm_num [Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four, Matrix.head_cons, Matrix.tail_cons, Fin.sum_univ_succ, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] <;> ring
  · norm_num [Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four, Matrix.head_cons, Matrix.tail_cons, Fin.sum_univ_succ, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] <;> ring
  · norm_num [Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four, Matrix.head_cons, Matrix.tail_cons, Fin.sum_univ_succ, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] <;> ring
  · norm_num [Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four, Matrix.head_cons, Matrix.tail_cons, Fin.sum_univ_succ, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] <;> ring
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainGeometryFinal.PeaksCell3

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainGeometryFinal.PeaksCell3

set_option maxHeartbeats 0 in
private theorem tetra4 (a b m : ℝ)
    (hq0 : 0 ≤ (25 / 4 : ℝ) * b + (-19 / 8 : ℝ))
    (hq1 : 0 ≤ (10 / 3 : ℝ) * a + (-25 / 8 : ℝ) * b + (-55 / 48 : ℝ))
    (hq2 : 0 ≤ (-10 / 3 : ℝ) * a + (5 / 2 : ℝ) * m + (5 / 6 : ℝ))
    (hq3 : 0 ≤ (-25 / 8 : ℝ) * b + (-5 / 2 : ℝ) * m + (59 / 16 : ℝ))
    : ∃ w : Fin 8 → ℝ, (∀ i, 0 ≤ w i) ∧ (∑ i, w i) = 1 ∧
      (∑ i, w i * vertices i 0) = a ∧ (∑ i, w i * vertices i 1) = b ∧
      (∑ i, w i * vertices i 2) = m := by
  simp only [vertices]
  refine ⟨![(-75 / 32 : ℝ) * b + (-5 / 2 : ℝ) * m + (217 / 64 : ℝ), (-10 / 3 : ℝ) * a + (25 / 32 : ℝ) * b + (5 / 2 : ℝ) * m + (103 / 192 : ℝ), (25 / 32 : ℝ) * b + (-19 / 64 : ℝ), (25 / 32 : ℝ) * b + (-19 / 64 : ℝ), (25 / 32 : ℝ) * b + (-19 / 64 : ℝ), (10 / 3 : ℝ) * a + (-75 / 32 : ℝ) * b + (-277 / 192 : ℝ), (25 / 32 : ℝ) * b + (-19 / 64 : ℝ), (25 / 32 : ℝ) * b + (-19 / 64 : ℝ)], ?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i <;> simp only [Matrix.cons_val_zero', Matrix.cons_val_succ', Matrix.cons_val_fin_one] <;> linarith only [hq0, hq1, hq2, hq3]
  · norm_num [Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four, Matrix.head_cons, Matrix.tail_cons, Fin.sum_univ_succ, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] <;> ring
  · norm_num [Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four, Matrix.head_cons, Matrix.tail_cons, Fin.sum_univ_succ, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] <;> ring
  · norm_num [Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four, Matrix.head_cons, Matrix.tail_cons, Fin.sum_univ_succ, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] <;> ring
  · norm_num [Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four, Matrix.head_cons, Matrix.tail_cons, Fin.sum_univ_succ, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] <;> ring
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainGeometryFinal.PeaksCell3

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainGeometryFinal.PeaksCell3

set_option maxHeartbeats 0 in
private theorem tetra5 (a b m : ℝ)
    (hq0 : 0 ≤ (25 / 4 : ℝ) * b + (-19 / 8 : ℝ))
    (hq1 : 0 ≤ (-25 / 8 : ℝ) * b + (5 / 2 : ℝ) * m + (-5 / 16 : ℝ))
    (hq2 : 0 ≤ (-10 / 3 : ℝ) * a + (-25 / 8 : ℝ) * b + (217 / 48 : ℝ))
    (hq3 : 0 ≤ (10 / 3 : ℝ) * a + (-5 / 2 : ℝ) * m + (-5 / 6 : ℝ))
    : ∃ w : Fin 8 → ℝ, (∀ i, 0 ≤ w i) ∧ (∑ i, w i) = 1 ∧
      (∑ i, w i * vertices i 0) = a ∧ (∑ i, w i * vertices i 1) = b ∧
      (∑ i, w i * vertices i 2) = m := by
  simp only [vertices]
  refine ⟨![(-10 / 3 : ℝ) * a + (-75 / 32 : ℝ) * b + (811 / 192 : ℝ), (25 / 32 : ℝ) * b + (-19 / 64 : ℝ), (25 / 32 : ℝ) * b + (-19 / 64 : ℝ), (25 / 32 : ℝ) * b + (-19 / 64 : ℝ), (10 / 3 : ℝ) * a + (25 / 32 : ℝ) * b + (-5 / 2 : ℝ) * m + (-217 / 192 : ℝ), (-75 / 32 : ℝ) * b + (5 / 2 : ℝ) * m + (-39 / 64 : ℝ), (25 / 32 : ℝ) * b + (-19 / 64 : ℝ), (25 / 32 : ℝ) * b + (-19 / 64 : ℝ)], ?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i <;> simp only [Matrix.cons_val_zero', Matrix.cons_val_succ', Matrix.cons_val_fin_one] <;> linarith only [hq0, hq1, hq2, hq3]
  · norm_num [Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four, Matrix.head_cons, Matrix.tail_cons, Fin.sum_univ_succ, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] <;> ring
  · norm_num [Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four, Matrix.head_cons, Matrix.tail_cons, Fin.sum_univ_succ, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] <;> ring
  · norm_num [Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four, Matrix.head_cons, Matrix.tail_cons, Fin.sum_univ_succ, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] <;> ring
  · norm_num [Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four, Matrix.head_cons, Matrix.tail_cons, Fin.sum_univ_succ, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] <;> ring
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainGeometryFinal.PeaksCell3

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainGeometryFinal.PeaksCell3

set_option maxHeartbeats 0 in
private theorem tetra6 (a b m : ℝ)
    (hq0 : 0 ≤ (-25 / 4 : ℝ) * b + (35 / 8 : ℝ))
    (hq1 : 0 ≤ (10 / 3 : ℝ) * a + (25 / 8 : ℝ) * b + (-217 / 48 : ℝ))
    (hq2 : 0 ≤ (-10 / 3 : ℝ) * a + (5 / 2 : ℝ) * m + (5 / 6 : ℝ))
    (hq3 : 0 ≤ (25 / 8 : ℝ) * b + (-5 / 2 : ℝ) * m + (5 / 16 : ℝ))
    : ∃ w : Fin 8 → ℝ, (∀ i, 0 ≤ w i) ∧ (∑ i, w i) = 1 ∧
      (∑ i, w i * vertices i 0) = a ∧ (∑ i, w i * vertices i 1) = b ∧
      (∑ i, w i * vertices i 2) = m := by
  simp only [vertices]
  refine ⟨![(-25 / 32 : ℝ) * b + (35 / 64 : ℝ), (-25 / 32 : ℝ) * b + (35 / 64 : ℝ), (75 / 32 : ℝ) * b + (-5 / 2 : ℝ) * m + (55 / 64 : ℝ), (-10 / 3 : ℝ) * a + (-25 / 32 : ℝ) * b + (5 / 2 : ℝ) * m + (265 / 192 : ℝ), (-25 / 32 : ℝ) * b + (35 / 64 : ℝ), (-25 / 32 : ℝ) * b + (35 / 64 : ℝ), (-25 / 32 : ℝ) * b + (35 / 64 : ℝ), (10 / 3 : ℝ) * a + (75 / 32 : ℝ) * b + (-763 / 192 : ℝ)], ?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i <;> simp only [Matrix.cons_val_zero', Matrix.cons_val_succ', Matrix.cons_val_fin_one] <;> linarith only [hq0, hq1, hq2, hq3]
  · norm_num [Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four, Matrix.head_cons, Matrix.tail_cons, Fin.sum_univ_succ, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] <;> ring
  · norm_num [Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four, Matrix.head_cons, Matrix.tail_cons, Fin.sum_univ_succ, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] <;> ring
  · norm_num [Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four, Matrix.head_cons, Matrix.tail_cons, Fin.sum_univ_succ, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] <;> ring
  · norm_num [Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four, Matrix.head_cons, Matrix.tail_cons, Fin.sum_univ_succ, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] <;> ring
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainGeometryFinal.PeaksCell3

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainGeometryFinal.PeaksCell3

set_option maxHeartbeats 0 in
private theorem tetra7 (a b m : ℝ)
    (hq0 : 0 ≤ (-25 / 4 : ℝ) * b + (35 / 8 : ℝ))
    (hq1 : 0 ≤ (25 / 8 : ℝ) * b + (5 / 2 : ℝ) * m + (-59 / 16 : ℝ))
    (hq2 : 0 ≤ (-10 / 3 : ℝ) * a + (25 / 8 : ℝ) * b + (55 / 48 : ℝ))
    (hq3 : 0 ≤ (10 / 3 : ℝ) * a + (-5 / 2 : ℝ) * m + (-5 / 6 : ℝ))
    : ∃ w : Fin 8 → ℝ, (∀ i, 0 ≤ w i) ∧ (∑ i, w i) = 1 ∧
      (∑ i, w i * vertices i 0) = a ∧ (∑ i, w i * vertices i 1) = b ∧
      (∑ i, w i * vertices i 2) = m := by
  simp only [vertices]
  refine ⟨![(-25 / 32 : ℝ) * b + (35 / 64 : ℝ), (-25 / 32 : ℝ) * b + (35 / 64 : ℝ), (-10 / 3 : ℝ) * a + (75 / 32 : ℝ) * b + (325 / 192 : ℝ), (-25 / 32 : ℝ) * b + (35 / 64 : ℝ), (-25 / 32 : ℝ) * b + (35 / 64 : ℝ), (-25 / 32 : ℝ) * b + (35 / 64 : ℝ), (10 / 3 : ℝ) * a + (-25 / 32 : ℝ) * b + (-5 / 2 : ℝ) * m + (-55 / 192 : ℝ), (75 / 32 : ℝ) * b + (5 / 2 : ℝ) * m + (-201 / 64 : ℝ)], ?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i <;> simp only [Matrix.cons_val_zero', Matrix.cons_val_succ', Matrix.cons_val_fin_one] <;> linarith only [hq0, hq1, hq2, hq3]
  · norm_num [Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four, Matrix.head_cons, Matrix.tail_cons, Fin.sum_univ_succ, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] <;> ring
  · norm_num [Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four, Matrix.head_cons, Matrix.tail_cons, Fin.sum_univ_succ, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] <;> ring
  · norm_num [Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four, Matrix.head_cons, Matrix.tail_cons, Fin.sum_univ_succ, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] <;> ring
  · norm_num [Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four, Matrix.head_cons, Matrix.tail_cons, Fin.sum_univ_succ, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] <;> ring
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainGeometryFinal.PeaksCell3

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainGeometryFinal.PeaksCell3

set_option maxHeartbeats 0 in
private theorem tetra8 (a b m : ℝ)
    (hq0 : 0 ≤ (5 : ℝ) * m + (-3 : ℝ))
    (hq1 : 0 ≤ (10 / 3 : ℝ) * a + (-5 / 2 : ℝ) * m + (-5 / 6 : ℝ))
    (hq2 : 0 ≤ (-10 / 3 : ℝ) * a + (25 / 8 : ℝ) * b + (55 / 48 : ℝ))
    (hq3 : 0 ≤ (-25 / 8 : ℝ) * b + (-5 / 2 : ℝ) * m + (59 / 16 : ℝ))
    : ∃ w : Fin 8 → ℝ, (∀ i, 0 ≤ w i) ∧ (∑ i, w i) = 1 ∧
      (∑ i, w i * vertices i 0) = a ∧ (∑ i, w i * vertices i 1) = b ∧
      (∑ i, w i * vertices i 2) = m := by
  simp only [vertices]
  refine ⟨![(-25 / 8 : ℝ) * b + (-15 / 8 : ℝ) * m + (53 / 16 : ℝ), (5 / 8 : ℝ) * m + (-3 / 8 : ℝ), (-10 / 3 : ℝ) * a + (25 / 8 : ℝ) * b + (5 / 8 : ℝ) * m + (37 / 48 : ℝ), (5 / 8 : ℝ) * m + (-3 / 8 : ℝ), (5 / 8 : ℝ) * m + (-3 / 8 : ℝ), (5 / 8 : ℝ) * m + (-3 / 8 : ℝ), (10 / 3 : ℝ) * a + (-15 / 8 : ℝ) * m + (-29 / 24 : ℝ), (5 / 8 : ℝ) * m + (-3 / 8 : ℝ)], ?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i <;> simp only [Matrix.cons_val_zero', Matrix.cons_val_succ', Matrix.cons_val_fin_one] <;> linarith only [hq0, hq1, hq2, hq3]
  · norm_num [Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four, Matrix.head_cons, Matrix.tail_cons, Fin.sum_univ_succ, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] <;> ring
  · norm_num [Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four, Matrix.head_cons, Matrix.tail_cons, Fin.sum_univ_succ, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] <;> ring
  · norm_num [Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four, Matrix.head_cons, Matrix.tail_cons, Fin.sum_univ_succ, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] <;> ring
  · norm_num [Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four, Matrix.head_cons, Matrix.tail_cons, Fin.sum_univ_succ, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] <;> ring
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainGeometryFinal.PeaksCell3

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainGeometryFinal.PeaksCell3

set_option maxHeartbeats 0 in
private theorem tetra9 (a b m : ℝ)
    (hq0 : 0 ≤ (5 : ℝ) * m + (-3 : ℝ))
    (hq1 : 0 ≤ (25 / 8 : ℝ) * b + (-5 / 2 : ℝ) * m + (5 / 16 : ℝ))
    (hq2 : 0 ≤ (-10 / 3 : ℝ) * a + (-5 / 2 : ℝ) * m + (29 / 6 : ℝ))
    (hq3 : 0 ≤ (10 / 3 : ℝ) * a + (-25 / 8 : ℝ) * b + (-55 / 48 : ℝ))
    : ∃ w : Fin 8 → ℝ, (∀ i, 0 ≤ w i) ∧ (∑ i, w i) = 1 ∧
      (∑ i, w i * vertices i 0) = a ∧ (∑ i, w i * vertices i 1) = b ∧
      (∑ i, w i * vertices i 2) = m := by
  simp only [vertices]
  refine ⟨![(-10 / 3 : ℝ) * a + (-15 / 8 : ℝ) * m + (107 / 24 : ℝ), (5 / 8 : ℝ) * m + (-3 / 8 : ℝ), (5 / 8 : ℝ) * m + (-3 / 8 : ℝ), (5 / 8 : ℝ) * m + (-3 / 8 : ℝ), (10 / 3 : ℝ) * a + (-25 / 8 : ℝ) * b + (5 / 8 : ℝ) * m + (-73 / 48 : ℝ), (5 / 8 : ℝ) * m + (-3 / 8 : ℝ), (25 / 8 : ℝ) * b + (-15 / 8 : ℝ) * m + (-1 / 16 : ℝ), (5 / 8 : ℝ) * m + (-3 / 8 : ℝ)], ?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i <;> simp only [Matrix.cons_val_zero', Matrix.cons_val_succ', Matrix.cons_val_fin_one] <;> linarith only [hq0, hq1, hq2, hq3]
  · norm_num [Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four, Matrix.head_cons, Matrix.tail_cons, Fin.sum_univ_succ, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] <;> ring
  · norm_num [Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four, Matrix.head_cons, Matrix.tail_cons, Fin.sum_univ_succ, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] <;> ring
  · norm_num [Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four, Matrix.head_cons, Matrix.tail_cons, Fin.sum_univ_succ, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] <;> ring
  · norm_num [Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four, Matrix.head_cons, Matrix.tail_cons, Fin.sum_univ_succ, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] <;> ring
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainGeometryFinal.PeaksCell3

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainGeometryFinal.PeaksCell3

set_option maxHeartbeats 0 in
private theorem tetra10 (a b m : ℝ)
    (hq0 : 0 ≤ (-5 : ℝ) * m + (5 : ℝ))
    (hq1 : 0 ≤ (10 / 3 : ℝ) * a + (5 / 2 : ℝ) * m + (-29 / 6 : ℝ))
    (hq2 : 0 ≤ (-10 / 3 : ℝ) * a + (25 / 8 : ℝ) * b + (55 / 48 : ℝ))
    (hq3 : 0 ≤ (-25 / 8 : ℝ) * b + (5 / 2 : ℝ) * m + (-5 / 16 : ℝ))
    : ∃ w : Fin 8 → ℝ, (∀ i, 0 ≤ w i) ∧ (∑ i, w i) = 1 ∧
      (∑ i, w i * vertices i 0) = a ∧ (∑ i, w i * vertices i 1) = b ∧
      (∑ i, w i * vertices i 2) = m := by
  simp only [vertices]
  refine ⟨![(-5 / 8 : ℝ) * m + (5 / 8 : ℝ), (-25 / 8 : ℝ) * b + (15 / 8 : ℝ) * m + (5 / 16 : ℝ), (-5 / 8 : ℝ) * m + (5 / 8 : ℝ), (-10 / 3 : ℝ) * a + (25 / 8 : ℝ) * b + (-5 / 8 : ℝ) * m + (85 / 48 : ℝ), (-5 / 8 : ℝ) * m + (5 / 8 : ℝ), (-5 / 8 : ℝ) * m + (5 / 8 : ℝ), (-5 / 8 : ℝ) * m + (5 / 8 : ℝ), (10 / 3 : ℝ) * a + (15 / 8 : ℝ) * m + (-101 / 24 : ℝ)], ?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i <;> simp only [Matrix.cons_val_zero', Matrix.cons_val_succ', Matrix.cons_val_fin_one] <;> linarith only [hq0, hq1, hq2, hq3]
  · norm_num [Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four, Matrix.head_cons, Matrix.tail_cons, Fin.sum_univ_succ, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] <;> ring
  · norm_num [Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four, Matrix.head_cons, Matrix.tail_cons, Fin.sum_univ_succ, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] <;> ring
  · norm_num [Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four, Matrix.head_cons, Matrix.tail_cons, Fin.sum_univ_succ, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] <;> ring
  · norm_num [Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four, Matrix.head_cons, Matrix.tail_cons, Fin.sum_univ_succ, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] <;> ring
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainGeometryFinal.PeaksCell3

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainGeometryFinal.PeaksCell3

set_option maxHeartbeats 0 in
private theorem tetra11 (a b m : ℝ)
    (hq0 : 0 ≤ (-5 : ℝ) * m + (5 : ℝ))
    (hq1 : 0 ≤ (25 / 8 : ℝ) * b + (5 / 2 : ℝ) * m + (-59 / 16 : ℝ))
    (hq2 : 0 ≤ (-10 / 3 : ℝ) * a + (5 / 2 : ℝ) * m + (5 / 6 : ℝ))
    (hq3 : 0 ≤ (10 / 3 : ℝ) * a + (-25 / 8 : ℝ) * b + (-55 / 48 : ℝ))
    : ∃ w : Fin 8 → ℝ, (∀ i, 0 ≤ w i) ∧ (∑ i, w i) = 1 ∧
      (∑ i, w i * vertices i 0) = a ∧ (∑ i, w i * vertices i 1) = b ∧
      (∑ i, w i * vertices i 2) = m := by
  simp only [vertices]
  refine ⟨![(-5 / 8 : ℝ) * m + (5 / 8 : ℝ), (-10 / 3 : ℝ) * a + (15 / 8 : ℝ) * m + (35 / 24 : ℝ), (-5 / 8 : ℝ) * m + (5 / 8 : ℝ), (-5 / 8 : ℝ) * m + (5 / 8 : ℝ), (-5 / 8 : ℝ) * m + (5 / 8 : ℝ), (10 / 3 : ℝ) * a + (-25 / 8 : ℝ) * b + (-5 / 8 : ℝ) * m + (-25 / 48 : ℝ), (-5 / 8 : ℝ) * m + (5 / 8 : ℝ), (25 / 8 : ℝ) * b + (15 / 8 : ℝ) * m + (-49 / 16 : ℝ)], ?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i <;> simp only [Matrix.cons_val_zero', Matrix.cons_val_succ', Matrix.cons_val_fin_one] <;> linarith only [hq0, hq1, hq2, hq3]
  · norm_num [Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four, Matrix.head_cons, Matrix.tail_cons, Fin.sum_univ_succ, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] <;> ring
  · norm_num [Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four, Matrix.head_cons, Matrix.tail_cons, Fin.sum_univ_succ, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] <;> ring
  · norm_num [Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four, Matrix.head_cons, Matrix.tail_cons, Fin.sum_univ_succ, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] <;> ring
  · norm_num [Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four, Matrix.head_cons, Matrix.tail_cons, Fin.sum_univ_succ, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] <;> ring
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainGeometryFinal.PeaksCell3

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainGeometryFinal.PeaksCell3

set_option maxHeartbeats 0 in
theorem _root_.solution (a b m : ℝ)
    (h0 : (7 / 10 : ℝ) ≤ (1 : ℝ) * a + (0 : ℝ))
    (h1 : (-1 : ℝ) ≤ (-1 : ℝ) * a + (0 : ℝ))
    (h2 : (19 / 50 : ℝ) ≤ (1 : ℝ) * b + (0 : ℝ))
    (h3 : (-7 / 10 : ℝ) ≤ (-1 : ℝ) * b + (0 : ℝ))
    (h4 : (3 / 5 : ℝ) ≤ (1 : ℝ) * m + (0 : ℝ))
    (h5 : (-1 : ℝ) ≤ (-1 : ℝ) * m + (0 : ℝ))
    (h6 : (0 : ℝ) ≤ (1 : ℝ) * a + (-1 : ℝ) * b + (0 : ℝ))
    : ∃ w : Fin 8 → ℝ, (∀ i, 0 ≤ w i) ∧ (∑ i, w i) = 1 ∧
      (∑ i, w i * vertices i 0) = a ∧ (∑ i, w i * vertices i 1) = b ∧
      (∑ i, w i * vertices i 2) = m := by
  simp only [vertices]
  by_cases hs1 : 0 ≤ (-10 / 3 : ℝ) * a + (25 / 8 : ℝ) * b + (55 / 48 : ℝ)
  ·
    by_cases hs2 : 0 ≤ (-25 / 8 : ℝ) * b + (5 / 2 : ℝ) * m + (-5 / 16 : ℝ)
    ·
      by_cases hs3 : 0 ≤ (-10 / 3 : ℝ) * a + (-5 / 2 : ℝ) * m + (29 / 6 : ℝ)
      ·
        have hq0 : 0 ≤ (20 / 3 : ℝ) * a + (-14 / 3 : ℝ) := by first | assumption | linarith
        have hq1 : 0 ≤ (-10 / 3 : ℝ) * a + (25 / 8 : ℝ) * b + (55 / 48 : ℝ) := by first | assumption | linarith
        have hq2 : 0 ≤ (-25 / 8 : ℝ) * b + (5 / 2 : ℝ) * m + (-5 / 16 : ℝ) := by first | assumption | linarith
        have hq3 : 0 ≤ (-10 / 3 : ℝ) * a + (-5 / 2 : ℝ) * m + (29 / 6 : ℝ) := by first | assumption | linarith
        exact tetra0 a b m hq0 hq1 hq2 hq3
      ·
        have hq0 : 0 ≤ (-5 : ℝ) * m + (5 : ℝ) := by first | assumption | linarith
        have hq1 : 0 ≤ (10 / 3 : ℝ) * a + (5 / 2 : ℝ) * m + (-29 / 6 : ℝ) := by first | assumption | linarith
        have hq2 : 0 ≤ (-10 / 3 : ℝ) * a + (25 / 8 : ℝ) * b + (55 / 48 : ℝ) := by first | assumption | linarith
        have hq3 : 0 ≤ (-25 / 8 : ℝ) * b + (5 / 2 : ℝ) * m + (-5 / 16 : ℝ) := by first | assumption | linarith
        exact tetra10 a b m hq0 hq1 hq2 hq3
    ·
      by_cases hs6 : 0 ≤ (-10 / 3 : ℝ) * a + (5 / 2 : ℝ) * m + (5 / 6 : ℝ)
      ·
        by_cases hs7 : 0 ≤ (-10 / 3 : ℝ) * a + (-25 / 8 : ℝ) * b + (217 / 48 : ℝ)
        ·
          have hq0 : 0 ≤ (20 / 3 : ℝ) * a + (-14 / 3 : ℝ) := by first | assumption | linarith
          have hq1 : 0 ≤ (-10 / 3 : ℝ) * a + (5 / 2 : ℝ) * m + (5 / 6 : ℝ) := by first | assumption | linarith
          have hq2 : 0 ≤ (-10 / 3 : ℝ) * a + (-25 / 8 : ℝ) * b + (217 / 48 : ℝ) := by first | assumption | linarith
          have hq3 : 0 ≤ (25 / 8 : ℝ) * b + (-5 / 2 : ℝ) * m + (5 / 16 : ℝ) := by first | assumption | linarith
          exact tetra1 a b m hq0 hq1 hq2 hq3
        ·
          have hq0 : 0 ≤ (-25 / 4 : ℝ) * b + (35 / 8 : ℝ) := by first | assumption | linarith
          have hq1 : 0 ≤ (10 / 3 : ℝ) * a + (25 / 8 : ℝ) * b + (-217 / 48 : ℝ) := by first | assumption | linarith
          have hq2 : 0 ≤ (-10 / 3 : ℝ) * a + (5 / 2 : ℝ) * m + (5 / 6 : ℝ) := by first | assumption | linarith
          have hq3 : 0 ≤ (25 / 8 : ℝ) * b + (-5 / 2 : ℝ) * m + (5 / 16 : ℝ) := by first | assumption | linarith
          exact tetra6 a b m hq0 hq1 hq2 hq3
      ·
        by_cases hs10 : 0 ≤ (10 / 3 : ℝ) * a + (25 / 8 : ℝ) * b + (-217 / 48 : ℝ)
        ·
          by_cases hs11 : 0 ≤ (-25 / 8 : ℝ) * b + (5 / 2 : ℝ) * m + (-5 / 16 : ℝ)
          ·
            have hq0 : 0 ≤ (-20 / 3 : ℝ) * a + (20 / 3 : ℝ) := by first | assumption | linarith
            have hq1 : 0 ≤ (10 / 3 : ℝ) * a + (25 / 8 : ℝ) * b + (-217 / 48 : ℝ) := by first | assumption | linarith
            have hq2 : 0 ≤ (-25 / 8 : ℝ) * b + (5 / 2 : ℝ) * m + (-5 / 16 : ℝ) := by first | assumption | linarith
            have hq3 : 0 ≤ (10 / 3 : ℝ) * a + (-5 / 2 : ℝ) * m + (-5 / 6 : ℝ) := by first | assumption | linarith
            exact tetra2 a b m hq0 hq1 hq2 hq3
          ·
            by_cases hs13 : 0 ≤ (10 / 3 : ℝ) * a + (5 / 2 : ℝ) * m + (-29 / 6 : ℝ)
            ·
              have hq0 : 0 ≤ (-25 / 4 : ℝ) * b + (35 / 8 : ℝ) := by first | assumption | linarith
              have hq1 : 0 ≤ (25 / 8 : ℝ) * b + (5 / 2 : ℝ) * m + (-59 / 16 : ℝ) := by first | assumption | linarith
              have hq2 : 0 ≤ (-10 / 3 : ℝ) * a + (25 / 8 : ℝ) * b + (55 / 48 : ℝ) := by first | assumption | linarith
              have hq3 : 0 ≤ (10 / 3 : ℝ) * a + (-5 / 2 : ℝ) * m + (-5 / 6 : ℝ) := by first | assumption | linarith
              exact tetra7 a b m hq0 hq1 hq2 hq3
            ·
              by_cases hs15 : 0 ≤ (10 / 3 : ℝ) * a + (-25 / 8 : ℝ) * b + (-55 / 48 : ℝ)
              ·
                have hq0 : 0 ≤ (5 : ℝ) * m + (-3 : ℝ) := by first | assumption | linarith
                have hq1 : 0 ≤ (10 / 3 : ℝ) * a + (-5 / 2 : ℝ) * m + (-5 / 6 : ℝ) := by first | assumption | linarith
                have hq2 : 0 ≤ (-10 / 3 : ℝ) * a + (25 / 8 : ℝ) * b + (55 / 48 : ℝ) := by first | assumption | linarith
                have hq3 : 0 ≤ (-25 / 8 : ℝ) * b + (-5 / 2 : ℝ) * m + (59 / 16 : ℝ) := by first | assumption | linarith
                exact tetra8 a b m hq0 hq1 hq2 hq3
              ·
                by_cases hs17 : 0 ≤ (-25 / 8 : ℝ) * b + (5 / 2 : ℝ) * m + (-5 / 16 : ℝ)
                ·
                  have hq0 : 0 ≤ (25 / 4 : ℝ) * b + (-19 / 8 : ℝ) := by first | assumption | linarith
                  have hq1 : 0 ≤ (-25 / 8 : ℝ) * b + (5 / 2 : ℝ) * m + (-5 / 16 : ℝ) := by first | assumption | linarith
                  have hq2 : 0 ≤ (-10 / 3 : ℝ) * a + (-25 / 8 : ℝ) * b + (217 / 48 : ℝ) := by first | assumption | linarith
                  have hq3 : 0 ≤ (10 / 3 : ℝ) * a + (-5 / 2 : ℝ) * m + (-5 / 6 : ℝ) := by first | assumption | linarith
                  exact tetra5 a b m hq0 hq1 hq2 hq3
                ·
                  by_cases hs19 : 0 ≤ (-10 / 3 : ℝ) * a + (5 / 2 : ℝ) * m + (5 / 6 : ℝ)
                  ·
                    have hq0 : 0 ≤ (-25 / 4 : ℝ) * b + (35 / 8 : ℝ) := by first | assumption | linarith
                    have hq1 : 0 ≤ (10 / 3 : ℝ) * a + (25 / 8 : ℝ) * b + (-217 / 48 : ℝ) := by first | assumption | linarith
                    have hq2 : 0 ≤ (-10 / 3 : ℝ) * a + (5 / 2 : ℝ) * m + (5 / 6 : ℝ) := by first | assumption | linarith
                    have hq3 : 0 ≤ (25 / 8 : ℝ) * b + (-5 / 2 : ℝ) * m + (5 / 16 : ℝ) := by first | assumption | linarith
                    exact tetra6 a b m hq0 hq1 hq2 hq3
                  ·
                    by_cases hs21 : 0 ≤ (25 / 8 : ℝ) * b + (5 / 2 : ℝ) * m + (-59 / 16 : ℝ)
                    ·
                      have hq0 : 0 ≤ (-25 / 4 : ℝ) * b + (35 / 8 : ℝ) := by first | assumption | linarith
                      have hq1 : 0 ≤ (25 / 8 : ℝ) * b + (5 / 2 : ℝ) * m + (-59 / 16 : ℝ) := by first | assumption | linarith
                      have hq2 : 0 ≤ (-10 / 3 : ℝ) * a + (25 / 8 : ℝ) * b + (55 / 48 : ℝ) := by first | assumption | linarith
                      have hq3 : 0 ≤ (10 / 3 : ℝ) * a + (-5 / 2 : ℝ) * m + (-5 / 6 : ℝ) := by first | assumption | linarith
                      exact tetra7 a b m hq0 hq1 hq2 hq3
                    ·
                      have hq0 : 0 ≤ (5 : ℝ) * m + (-3 : ℝ) := by first | assumption | linarith
                      have hq1 : 0 ≤ (10 / 3 : ℝ) * a + (-5 / 2 : ℝ) * m + (-5 / 6 : ℝ) := by first | assumption | linarith
                      have hq2 : 0 ≤ (-10 / 3 : ℝ) * a + (25 / 8 : ℝ) * b + (55 / 48 : ℝ) := by first | assumption | linarith
                      have hq3 : 0 ≤ (-25 / 8 : ℝ) * b + (-5 / 2 : ℝ) * m + (59 / 16 : ℝ) := by first | assumption | linarith
                      exact tetra8 a b m hq0 hq1 hq2 hq3
        ·
          have hq0 : 0 ≤ (5 : ℝ) * m + (-3 : ℝ) := by first | assumption | linarith
          have hq1 : 0 ≤ (10 / 3 : ℝ) * a + (-5 / 2 : ℝ) * m + (-5 / 6 : ℝ) := by first | assumption | linarith
          have hq2 : 0 ≤ (-10 / 3 : ℝ) * a + (25 / 8 : ℝ) * b + (55 / 48 : ℝ) := by first | assumption | linarith
          have hq3 : 0 ≤ (-25 / 8 : ℝ) * b + (-5 / 2 : ℝ) * m + (59 / 16 : ℝ) := by first | assumption | linarith
          exact tetra8 a b m hq0 hq1 hq2 hq3
  ·
    by_cases hs25 : 0 ≤ (-10 / 3 : ℝ) * a + (5 / 2 : ℝ) * m + (5 / 6 : ℝ)
    ·
      by_cases hs26 : 0 ≤ (-10 / 3 : ℝ) * a + (-25 / 8 : ℝ) * b + (217 / 48 : ℝ)
      ·
        by_cases hs27 : 0 ≤ (25 / 8 : ℝ) * b + (-5 / 2 : ℝ) * m + (5 / 16 : ℝ)
        ·
          have hq0 : 0 ≤ (20 / 3 : ℝ) * a + (-14 / 3 : ℝ) := by first | assumption | linarith
          have hq1 : 0 ≤ (-10 / 3 : ℝ) * a + (5 / 2 : ℝ) * m + (5 / 6 : ℝ) := by first | assumption | linarith
          have hq2 : 0 ≤ (-10 / 3 : ℝ) * a + (-25 / 8 : ℝ) * b + (217 / 48 : ℝ) := by first | assumption | linarith
          have hq3 : 0 ≤ (25 / 8 : ℝ) * b + (-5 / 2 : ℝ) * m + (5 / 16 : ℝ) := by first | assumption | linarith
          exact tetra1 a b m hq0 hq1 hq2 hq3
        ·
          by_cases hs29 : 0 ≤ (10 / 3 : ℝ) * a + (25 / 8 : ℝ) * b + (-217 / 48 : ℝ)
          ·
            have hq0 : 0 ≤ (-5 : ℝ) * m + (5 : ℝ) := by first | assumption | linarith
            have hq1 : 0 ≤ (25 / 8 : ℝ) * b + (5 / 2 : ℝ) * m + (-59 / 16 : ℝ) := by first | assumption | linarith
            have hq2 : 0 ≤ (-10 / 3 : ℝ) * a + (5 / 2 : ℝ) * m + (5 / 6 : ℝ) := by first | assumption | linarith
            have hq3 : 0 ≤ (10 / 3 : ℝ) * a + (-25 / 8 : ℝ) * b + (-55 / 48 : ℝ) := by first | assumption | linarith
            exact tetra11 a b m hq0 hq1 hq2 hq3
          ·
            by_cases hs31 : 0 ≤ (10 / 3 : ℝ) * a + (5 / 2 : ℝ) * m + (-29 / 6 : ℝ)
            ·
              by_cases hs32 : 0 ≤ (25 / 8 : ℝ) * b + (-5 / 2 : ℝ) * m + (5 / 16 : ℝ)
              ·
                have hq0 : 0 ≤ (-20 / 3 : ℝ) * a + (20 / 3 : ℝ) := by first | assumption | linarith
                have hq1 : 0 ≤ (10 / 3 : ℝ) * a + (5 / 2 : ℝ) * m + (-29 / 6 : ℝ) := by first | assumption | linarith
                have hq2 : 0 ≤ (10 / 3 : ℝ) * a + (-25 / 8 : ℝ) * b + (-55 / 48 : ℝ) := by first | assumption | linarith
                have hq3 : 0 ≤ (25 / 8 : ℝ) * b + (-5 / 2 : ℝ) * m + (5 / 16 : ℝ) := by first | assumption | linarith
                exact tetra3 a b m hq0 hq1 hq2 hq3
              ·
                by_cases hs34 : 0 ≤ (-25 / 8 : ℝ) * b + (-5 / 2 : ℝ) * m + (59 / 16 : ℝ)
                ·
                  have hq0 : 0 ≤ (25 / 4 : ℝ) * b + (-19 / 8 : ℝ) := by first | assumption | linarith
                  have hq1 : 0 ≤ (10 / 3 : ℝ) * a + (-25 / 8 : ℝ) * b + (-55 / 48 : ℝ) := by first | assumption | linarith
                  have hq2 : 0 ≤ (-10 / 3 : ℝ) * a + (5 / 2 : ℝ) * m + (5 / 6 : ℝ) := by first | assumption | linarith
                  have hq3 : 0 ≤ (-25 / 8 : ℝ) * b + (-5 / 2 : ℝ) * m + (59 / 16 : ℝ) := by first | assumption | linarith
                  exact tetra4 a b m hq0 hq1 hq2 hq3
                ·
                  have hq0 : 0 ≤ (-5 : ℝ) * m + (5 : ℝ) := by first | assumption | linarith
                  have hq1 : 0 ≤ (25 / 8 : ℝ) * b + (5 / 2 : ℝ) * m + (-59 / 16 : ℝ) := by first | assumption | linarith
                  have hq2 : 0 ≤ (-10 / 3 : ℝ) * a + (5 / 2 : ℝ) * m + (5 / 6 : ℝ) := by first | assumption | linarith
                  have hq3 : 0 ≤ (10 / 3 : ℝ) * a + (-25 / 8 : ℝ) * b + (-55 / 48 : ℝ) := by first | assumption | linarith
                  exact tetra11 a b m hq0 hq1 hq2 hq3
            ·
              have hq0 : 0 ≤ (25 / 4 : ℝ) * b + (-19 / 8 : ℝ) := by first | assumption | linarith
              have hq1 : 0 ≤ (10 / 3 : ℝ) * a + (-25 / 8 : ℝ) * b + (-55 / 48 : ℝ) := by first | assumption | linarith
              have hq2 : 0 ≤ (-10 / 3 : ℝ) * a + (5 / 2 : ℝ) * m + (5 / 6 : ℝ) := by first | assumption | linarith
              have hq3 : 0 ≤ (-25 / 8 : ℝ) * b + (-5 / 2 : ℝ) * m + (59 / 16 : ℝ) := by first | assumption | linarith
              exact tetra4 a b m hq0 hq1 hq2 hq3
      ·
        have hq0 : 0 ≤ (-5 : ℝ) * m + (5 : ℝ) := by first | assumption | linarith
        have hq1 : 0 ≤ (25 / 8 : ℝ) * b + (5 / 2 : ℝ) * m + (-59 / 16 : ℝ) := by first | assumption | linarith
        have hq2 : 0 ≤ (-10 / 3 : ℝ) * a + (5 / 2 : ℝ) * m + (5 / 6 : ℝ) := by first | assumption | linarith
        have hq3 : 0 ≤ (10 / 3 : ℝ) * a + (-25 / 8 : ℝ) * b + (-55 / 48 : ℝ) := by first | assumption | linarith
        exact tetra11 a b m hq0 hq1 hq2 hq3
    ·
      by_cases hs39 : 0 ≤ (10 / 3 : ℝ) * a + (25 / 8 : ℝ) * b + (-217 / 48 : ℝ)
      ·
        by_cases hs40 : 0 ≤ (-25 / 8 : ℝ) * b + (5 / 2 : ℝ) * m + (-5 / 16 : ℝ)
        ·
          have hq0 : 0 ≤ (-20 / 3 : ℝ) * a + (20 / 3 : ℝ) := by first | assumption | linarith
          have hq1 : 0 ≤ (10 / 3 : ℝ) * a + (25 / 8 : ℝ) * b + (-217 / 48 : ℝ) := by first | assumption | linarith
          have hq2 : 0 ≤ (-25 / 8 : ℝ) * b + (5 / 2 : ℝ) * m + (-5 / 16 : ℝ) := by first | assumption | linarith
          have hq3 : 0 ≤ (10 / 3 : ℝ) * a + (-5 / 2 : ℝ) * m + (-5 / 6 : ℝ) := by first | assumption | linarith
          exact tetra2 a b m hq0 hq1 hq2 hq3
        ·
          by_cases hs42 : 0 ≤ (10 / 3 : ℝ) * a + (5 / 2 : ℝ) * m + (-29 / 6 : ℝ)
          ·
            have hq0 : 0 ≤ (-20 / 3 : ℝ) * a + (20 / 3 : ℝ) := by first | assumption | linarith
            have hq1 : 0 ≤ (10 / 3 : ℝ) * a + (5 / 2 : ℝ) * m + (-29 / 6 : ℝ) := by first | assumption | linarith
            have hq2 : 0 ≤ (10 / 3 : ℝ) * a + (-25 / 8 : ℝ) * b + (-55 / 48 : ℝ) := by first | assumption | linarith
            have hq3 : 0 ≤ (25 / 8 : ℝ) * b + (-5 / 2 : ℝ) * m + (5 / 16 : ℝ) := by first | assumption | linarith
            exact tetra3 a b m hq0 hq1 hq2 hq3
          ·
            have hq0 : 0 ≤ (5 : ℝ) * m + (-3 : ℝ) := by first | assumption | linarith
            have hq1 : 0 ≤ (25 / 8 : ℝ) * b + (-5 / 2 : ℝ) * m + (5 / 16 : ℝ) := by first | assumption | linarith
            have hq2 : 0 ≤ (-10 / 3 : ℝ) * a + (-5 / 2 : ℝ) * m + (29 / 6 : ℝ) := by first | assumption | linarith
            have hq3 : 0 ≤ (10 / 3 : ℝ) * a + (-25 / 8 : ℝ) * b + (-55 / 48 : ℝ) := by first | assumption | linarith
            exact tetra9 a b m hq0 hq1 hq2 hq3
      ·
        by_cases hs45 : 0 ≤ (10 / 3 : ℝ) * a + (5 / 2 : ℝ) * m + (-29 / 6 : ℝ)
        ·
          have hq0 : 0 ≤ (25 / 4 : ℝ) * b + (-19 / 8 : ℝ) := by first | assumption | linarith
          have hq1 : 0 ≤ (-25 / 8 : ℝ) * b + (5 / 2 : ℝ) * m + (-5 / 16 : ℝ) := by first | assumption | linarith
          have hq2 : 0 ≤ (-10 / 3 : ℝ) * a + (-25 / 8 : ℝ) * b + (217 / 48 : ℝ) := by first | assumption | linarith
          have hq3 : 0 ≤ (10 / 3 : ℝ) * a + (-5 / 2 : ℝ) * m + (-5 / 6 : ℝ) := by first | assumption | linarith
          exact tetra5 a b m hq0 hq1 hq2 hq3
        ·
          by_cases hs47 : 0 ≤ (-10 / 3 : ℝ) * a + (5 / 2 : ℝ) * m + (5 / 6 : ℝ)
          ·
            have hq0 : 0 ≤ (25 / 4 : ℝ) * b + (-19 / 8 : ℝ) := by first | assumption | linarith
            have hq1 : 0 ≤ (10 / 3 : ℝ) * a + (-25 / 8 : ℝ) * b + (-55 / 48 : ℝ) := by first | assumption | linarith
            have hq2 : 0 ≤ (-10 / 3 : ℝ) * a + (5 / 2 : ℝ) * m + (5 / 6 : ℝ) := by first | assumption | linarith
            have hq3 : 0 ≤ (-25 / 8 : ℝ) * b + (-5 / 2 : ℝ) * m + (59 / 16 : ℝ) := by first | assumption | linarith
            exact tetra4 a b m hq0 hq1 hq2 hq3
          ·
            by_cases hs49 : 0 ≤ (-25 / 8 : ℝ) * b + (5 / 2 : ℝ) * m + (-5 / 16 : ℝ)
            ·
              have hq0 : 0 ≤ (25 / 4 : ℝ) * b + (-19 / 8 : ℝ) := by first | assumption | linarith
              have hq1 : 0 ≤ (-25 / 8 : ℝ) * b + (5 / 2 : ℝ) * m + (-5 / 16 : ℝ) := by first | assumption | linarith
              have hq2 : 0 ≤ (-10 / 3 : ℝ) * a + (-25 / 8 : ℝ) * b + (217 / 48 : ℝ) := by first | assumption | linarith
              have hq3 : 0 ≤ (10 / 3 : ℝ) * a + (-5 / 2 : ℝ) * m + (-5 / 6 : ℝ) := by first | assumption | linarith
              exact tetra5 a b m hq0 hq1 hq2 hq3
            ·
              have hq0 : 0 ≤ (5 : ℝ) * m + (-3 : ℝ) := by first | assumption | linarith
              have hq1 : 0 ≤ (25 / 8 : ℝ) * b + (-5 / 2 : ℝ) * m + (5 / 16 : ℝ) := by first | assumption | linarith
              have hq2 : 0 ≤ (-10 / 3 : ℝ) * a + (-5 / 2 : ℝ) * m + (29 / 6 : ℝ) := by first | assumption | linarith
              have hq3 : 0 ≤ (10 / 3 : ℝ) * a + (-25 / 8 : ℝ) * b + (-55 / 48 : ℝ) := by first | assumption | linarith
              exact tetra9 a b m hq0 hq1 hq2 hq3
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainGeometryFinal.PeaksCell3
