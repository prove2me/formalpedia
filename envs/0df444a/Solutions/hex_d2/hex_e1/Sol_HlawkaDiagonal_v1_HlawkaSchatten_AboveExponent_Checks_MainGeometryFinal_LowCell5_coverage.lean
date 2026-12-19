-- Prove2me | solution 1 for HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainGeometryFinal.LowCell5.coverage
-- status  : ACCEPTED   (prove)
-- author  : @savarin
-- created : 2026-12-18T03:04:42.107861+00:00
-- url     : https://prove2.me/submissions/d85c39ce-c83a-478c-bf94-bdee9e1c285f

import Definitions.hex_47.hex_ae.Def_HlawkaDiagonal_v1_Data_FinalSupport_AboveExponent_Checks_MainGeometryFinal_LowCell5Final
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

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainGeometryFinal.LowCell5

set_option maxHeartbeats 0 in
private theorem tetra0 (a b m : ℝ)
    (hq0 : 0 ≤ (25 / 2 : ℝ) * a + (-21 / 2 : ℝ))
    (hq1 : 0 ≤ (-25 / 4 : ℝ) * a + (25 / 6 : ℝ) * b + (17 / 4 : ℝ))
    (hq2 : 0 ≤ (-2375 / 2148 : ℝ) * a + (-25 / 6 : ℝ) * b + (1250 / 537 : ℝ) * m + (3991 / 2148 : ℝ))
    (hq3 : 0 ≤ (-5525 / 1074 : ℝ) * a + (-1250 / 537 : ℝ) * m + (5791 / 1074 : ℝ))
    : ∃ w : Fin 8 → ℝ, (∀ i, 0 ≤ w i) ∧ (∑ i, w i) = 1 ∧
      (∑ i, w i * vertices i 0) = a ∧ (∑ i, w i * vertices i 1) = b ∧
      (∑ i, w i * vertices i 2) = m := by
  simp only [vertices]
  refine ⟨![(-30775 / 8592 : ℝ) * a + (-1250 / 537 : ℝ) * m + (35051 / 8592 : ℝ), (3925 / 8592 : ℝ) * a + (-25 / 6 : ℝ) * b + (1250 / 537 : ℝ) * m + (4687 / 8592 : ℝ), (25 / 16 : ℝ) * a + (-21 / 16 : ℝ), (-75 / 16 : ℝ) * a + (25 / 6 : ℝ) * b + (47 / 16 : ℝ), (25 / 16 : ℝ) * a + (-21 / 16 : ℝ), (25 / 16 : ℝ) * a + (-21 / 16 : ℝ), (25 / 16 : ℝ) * a + (-21 / 16 : ℝ), (25 / 16 : ℝ) * a + (-21 / 16 : ℝ)], ?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i <;> simp only [Matrix.cons_val_zero', Matrix.cons_val_succ', Matrix.cons_val_fin_one] <;> linarith only [hq0, hq1, hq2, hq3]
  · norm_num [Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four, Matrix.head_cons, Matrix.tail_cons, Fin.sum_univ_succ, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] <;> ring
  · norm_num [Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four, Matrix.head_cons, Matrix.tail_cons, Fin.sum_univ_succ, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] <;> ring
  · norm_num [Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four, Matrix.head_cons, Matrix.tail_cons, Fin.sum_univ_succ, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] <;> ring
  · norm_num [Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four, Matrix.head_cons, Matrix.tail_cons, Fin.sum_univ_succ, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] <;> ring
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainGeometryFinal.LowCell5

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainGeometryFinal.LowCell5

set_option maxHeartbeats 0 in
private theorem tetra1 (a b m : ℝ)
    (hq0 : 0 ≤ (25 / 2 : ℝ) * a + (-21 / 2 : ℝ))
    (hq1 : 0 ≤ (-6475 / 846 : ℝ) * a + (-475 / 423 : ℝ) * b + (1250 / 423 : ℝ) * m + (5591 / 846 : ℝ))
    (hq2 : 0 ≤ (-25 / 4 : ℝ) * a + (-25 / 6 : ℝ) * b + (29 / 4 : ℝ))
    (hq3 : 0 ≤ (2375 / 1692 : ℝ) * a + (4475 / 846 : ℝ) * b + (-1250 / 423 : ℝ) * m + (-3991 / 1692 : ℝ))
    : ∃ w : Fin 8 → ℝ, (∀ i, 0 ≤ w i) ∧ (∑ i, w i) = 1 ∧
      (∑ i, w i * vertices i 0) = a ∧ (∑ i, w i * vertices i 1) = b ∧
      (∑ i, w i * vertices i 2) = m := by
  simp only [vertices]
  refine ⟨![(-75 / 16 : ℝ) * a + (-25 / 6 : ℝ) * b + (95 / 16 : ℝ), (25 / 16 : ℝ) * a + (-21 / 16 : ℝ), (20075 / 6768 : ℝ) * a + (4475 / 846 : ℝ) * b + (-1250 / 423 : ℝ) * m + (-24847 / 6768 : ℝ), (-41225 / 6768 : ℝ) * a + (-475 / 423 : ℝ) * b + (1250 / 423 : ℝ) * m + (35845 / 6768 : ℝ), (25 / 16 : ℝ) * a + (-21 / 16 : ℝ), (25 / 16 : ℝ) * a + (-21 / 16 : ℝ), (25 / 16 : ℝ) * a + (-21 / 16 : ℝ), (25 / 16 : ℝ) * a + (-21 / 16 : ℝ)], ?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i <;> simp only [Matrix.cons_val_zero', Matrix.cons_val_succ', Matrix.cons_val_fin_one] <;> linarith only [hq0, hq1, hq2, hq3]
  · norm_num [Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four, Matrix.head_cons, Matrix.tail_cons, Fin.sum_univ_succ, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] <;> ring
  · norm_num [Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four, Matrix.head_cons, Matrix.tail_cons, Fin.sum_univ_succ, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] <;> ring
  · norm_num [Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four, Matrix.head_cons, Matrix.tail_cons, Fin.sum_univ_succ, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] <;> ring
  · norm_num [Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four, Matrix.head_cons, Matrix.tail_cons, Fin.sum_univ_succ, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] <;> ring
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainGeometryFinal.LowCell5

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainGeometryFinal.LowCell5

set_option maxHeartbeats 0 in
private theorem tetra2 (a b m : ℝ)
    (hq0 : 0 ≤ (-25 / 2 : ℝ) * a + (25 / 2 : ℝ))
    (hq1 : 0 ≤ (25 / 4 : ℝ) * a + (25 / 6 : ℝ) * b + (-29 / 4 : ℝ))
    (hq2 : 0 ≤ (475 / 1844 : ℝ) * a + (-25 / 6 : ℝ) * b + (1250 / 461 : ℝ) * m + (913 / 1844 : ℝ))
    (hq3 : 0 ≤ (5525 / 922 : ℝ) * a + (-1250 / 461 : ℝ) * m + (-4375 / 922 : ℝ))
    : ∃ w : Fin 8 → ℝ, (∀ i, 0 ≤ w i) ∧ (∑ i, w i) = 1 ∧
      (∑ i, w i * vertices i 0) = a ∧ (∑ i, w i * vertices i 1) = b ∧
      (∑ i, w i * vertices i 2) = m := by
  simp only [vertices]
  refine ⟨![(-25 / 16 : ℝ) * a + (25 / 16 : ℝ), (-25 / 16 : ℝ) * a + (25 / 16 : ℝ), (-25 / 16 : ℝ) * a + (25 / 16 : ℝ), (-25 / 16 : ℝ) * a + (25 / 16 : ℝ), (32675 / 7376 : ℝ) * a + (-1250 / 461 : ℝ) * m + (-23475 / 7376 : ℝ), (-9625 / 7376 : ℝ) * a + (-25 / 6 : ℝ) * b + (1250 / 461 : ℝ) * m + (15177 / 7376 : ℝ), (-25 / 16 : ℝ) * a + (25 / 16 : ℝ), (75 / 16 : ℝ) * a + (25 / 6 : ℝ) * b + (-91 / 16 : ℝ)], ?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i <;> simp only [Matrix.cons_val_zero', Matrix.cons_val_succ', Matrix.cons_val_fin_one] <;> linarith only [hq0, hq1, hq2, hq3]
  · norm_num [Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four, Matrix.head_cons, Matrix.tail_cons, Fin.sum_univ_succ, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] <;> ring
  · norm_num [Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four, Matrix.head_cons, Matrix.tail_cons, Fin.sum_univ_succ, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] <;> ring
  · norm_num [Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four, Matrix.head_cons, Matrix.tail_cons, Fin.sum_univ_succ, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] <;> ring
  · norm_num [Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four, Matrix.head_cons, Matrix.tail_cons, Fin.sum_univ_succ, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] <;> ring
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainGeometryFinal.LowCell5

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainGeometryFinal.LowCell5

set_option maxHeartbeats 0 in
private theorem tetra3 (a b m : ℝ)
    (hq0 : 0 ≤ (-25 / 2 : ℝ) * a + (25 / 2 : ℝ))
    (hq1 : 0 ≤ (4575 / 694 : ℝ) * a + (-475 / 347 : ℝ) * b + (1250 / 347 : ℝ) * m + (-4575 / 694 : ℝ))
    (hq2 : 0 ≤ (25 / 4 : ℝ) * a + (-25 / 6 : ℝ) * b + (-17 / 4 : ℝ))
    (hq3 : 0 ≤ (-475 / 1388 : ℝ) * a + (11525 / 2082 : ℝ) * b + (-1250 / 347 : ℝ) * m + (-913 / 1388 : ℝ))
    : ∃ w : Fin 8 → ℝ, (∀ i, 0 ≤ w i) ∧ (∑ i, w i) = 1 ∧
      (∑ i, w i * vertices i 0) = a ∧ (∑ i, w i * vertices i 1) = b ∧
      (∑ i, w i * vertices i 2) = m := by
  simp only [vertices]
  refine ⟨![(-25 / 16 : ℝ) * a + (25 / 16 : ℝ), (-25 / 16 : ℝ) * a + (25 / 16 : ℝ), (-25 / 16 : ℝ) * a + (25 / 16 : ℝ), (-25 / 16 : ℝ) * a + (25 / 16 : ℝ), (75 / 16 : ℝ) * a + (-25 / 6 : ℝ) * b + (-43 / 16 : ℝ), (-25 / 16 : ℝ) * a + (25 / 16 : ℝ), (-10575 / 5552 : ℝ) * a + (11525 / 2082 : ℝ) * b + (-1250 / 347 : ℝ) * m + (5023 / 5552 : ℝ), (27925 / 5552 : ℝ) * a + (-475 / 347 : ℝ) * b + (1250 / 347 : ℝ) * m + (-27925 / 5552 : ℝ)], ?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i <;> simp only [Matrix.cons_val_zero', Matrix.cons_val_succ', Matrix.cons_val_fin_one] <;> linarith only [hq0, hq1, hq2, hq3]
  · norm_num [Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four, Matrix.head_cons, Matrix.tail_cons, Fin.sum_univ_succ, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] <;> ring
  · norm_num [Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four, Matrix.head_cons, Matrix.tail_cons, Fin.sum_univ_succ, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] <;> ring
  · norm_num [Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four, Matrix.head_cons, Matrix.tail_cons, Fin.sum_univ_succ, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] <;> ring
  · norm_num [Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four, Matrix.head_cons, Matrix.tail_cons, Fin.sum_univ_succ, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] <;> ring
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainGeometryFinal.LowCell5

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainGeometryFinal.LowCell5

set_option maxHeartbeats 0 in
private theorem tetra4 (a b m : ℝ)
    (hq0 : 0 ≤ (25 / 3 : ℝ) * b + (-2 : ℝ))
    (hq1 : 0 ≤ (25 / 4 : ℝ) * a + (-25 / 6 : ℝ) * b + (-17 / 4 : ℝ))
    (hq2 : 0 ≤ (-25 / 4 : ℝ) * a + (-2375 / 3222 : ℝ) * b + (1250 / 537 : ℝ) * m + (3835 / 716 : ℝ))
    (hq3 : 0 ≤ (-5525 / 1611 : ℝ) * b + (-1250 / 537 : ℝ) * m + (339 / 179 : ℝ))
    : ∃ w : Fin 8 → ℝ, (∀ i, 0 ≤ w i) ∧ (∑ i, w i) = 1 ∧
      (∑ i, w i * vertices i 0) = a ∧ (∑ i, w i * vertices i 1) = b ∧
      (∑ i, w i * vertices i 2) = m := by
  simp only [vertices]
  refine ⟨![(-30775 / 12888 : ℝ) * b + (-1250 / 537 : ℝ) * m + (1177 / 716 : ℝ), (-25 / 4 : ℝ) * a + (3925 / 12888 : ℝ) * b + (1250 / 537 : ℝ) * m + (914 / 179 : ℝ), (25 / 24 : ℝ) * b + (-1 / 4 : ℝ), (25 / 24 : ℝ) * b + (-1 / 4 : ℝ), (25 / 24 : ℝ) * b + (-1 / 4 : ℝ), (25 / 4 : ℝ) * a + (-25 / 8 : ℝ) * b + (-9 / 2 : ℝ), (25 / 24 : ℝ) * b + (-1 / 4 : ℝ), (25 / 24 : ℝ) * b + (-1 / 4 : ℝ)], ?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i <;> simp only [Matrix.cons_val_zero', Matrix.cons_val_succ', Matrix.cons_val_fin_one] <;> linarith only [hq0, hq1, hq2, hq3]
  · norm_num [Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four, Matrix.head_cons, Matrix.tail_cons, Fin.sum_univ_succ, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] <;> ring
  · norm_num [Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four, Matrix.head_cons, Matrix.tail_cons, Fin.sum_univ_succ, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] <;> ring
  · norm_num [Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four, Matrix.head_cons, Matrix.tail_cons, Fin.sum_univ_succ, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] <;> ring
  · norm_num [Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four, Matrix.head_cons, Matrix.tail_cons, Fin.sum_univ_succ, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] <;> ring
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainGeometryFinal.LowCell5

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainGeometryFinal.LowCell5

set_option maxHeartbeats 0 in
private theorem tetra5 (a b m : ℝ)
    (hq0 : 0 ≤ (25 / 3 : ℝ) * b + (-2 : ℝ))
    (hq1 : 0 ≤ (-475 / 461 : ℝ) * a + (-6950 / 1383 : ℝ) * b + (1250 / 461 : ℝ) * m + (917 / 461 : ℝ))
    (hq2 : 0 ≤ (-25 / 4 : ℝ) * a + (-25 / 6 : ℝ) * b + (29 / 4 : ℝ))
    (hq3 : 0 ≤ (13425 / 1844 : ℝ) * a + (2375 / 2766 : ℝ) * b + (-1250 / 461 : ℝ) * m + (-11505 / 1844 : ℝ))
    : ∃ w : Fin 8 → ℝ, (∀ i, 0 ≤ w i) ∧ (∑ i, w i) = 1 ∧
      (∑ i, w i * vertices i 0) = a ∧ (∑ i, w i * vertices i 1) = b ∧
      (∑ i, w i * vertices i 2) = m := by
  simp only [vertices]
  refine ⟨![(-25 / 4 : ℝ) * a + (-25 / 8 : ℝ) * b + (7 : ℝ), (25 / 24 : ℝ) * b + (-1 / 4 : ℝ), (25 / 24 : ℝ) * b + (-1 / 4 : ℝ), (25 / 24 : ℝ) * b + (-1 / 4 : ℝ), (13425 / 1844 : ℝ) * a + (21025 / 11064 : ℝ) * b + (-1250 / 461 : ℝ) * m + (-5983 / 922 : ℝ), (-475 / 461 : ℝ) * a + (-44075 / 11064 : ℝ) * b + (1250 / 461 : ℝ) * m + (3207 / 1844 : ℝ), (25 / 24 : ℝ) * b + (-1 / 4 : ℝ), (25 / 24 : ℝ) * b + (-1 / 4 : ℝ)], ?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i <;> simp only [Matrix.cons_val_zero', Matrix.cons_val_succ', Matrix.cons_val_fin_one] <;> linarith only [hq0, hq1, hq2, hq3]
  · norm_num [Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four, Matrix.head_cons, Matrix.tail_cons, Fin.sum_univ_succ, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] <;> ring
  · norm_num [Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four, Matrix.head_cons, Matrix.tail_cons, Fin.sum_univ_succ, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] <;> ring
  · norm_num [Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four, Matrix.head_cons, Matrix.tail_cons, Fin.sum_univ_succ, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] <;> ring
  · norm_num [Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four, Matrix.head_cons, Matrix.tail_cons, Fin.sum_univ_succ, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] <;> ring
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainGeometryFinal.LowCell5

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainGeometryFinal.LowCell5

set_option maxHeartbeats 0 in
private theorem tetra6 (a b m : ℝ)
    (hq0 : 0 ≤ (-25 / 3 : ℝ) * b + (4 : ℝ))
    (hq1 : 0 ≤ (25 / 4 : ℝ) * a + (25 / 6 : ℝ) * b + (-29 / 4 : ℝ))
    (hq2 : 0 ≤ (-25 / 4 : ℝ) * a + (-475 / 2538 : ℝ) * b + (1250 / 423 : ℝ) * m + (2809 / 564 : ℝ))
    (hq3 : 0 ≤ (5525 / 1269 : ℝ) * b + (-1250 / 423 : ℝ) * m + (-103 / 141 : ℝ))
    : ∃ w : Fin 8 → ℝ, (∀ i, 0 ≤ w i) ∧ (∑ i, w i) = 1 ∧
      (∑ i, w i * vertices i 0) = a ∧ (∑ i, w i * vertices i 1) = b ∧
      (∑ i, w i * vertices i 2) = m := by
  simp only [vertices]
  refine ⟨![(-25 / 24 : ℝ) * b + (1 / 2 : ℝ), (-25 / 24 : ℝ) * b + (1 / 2 : ℝ), (33625 / 10152 : ℝ) * b + (-1250 / 423 : ℝ) * m + (-65 / 282 : ℝ), (-25 / 4 : ℝ) * a + (-12475 / 10152 : ℝ) * b + (1250 / 423 : ℝ) * m + (3091 / 564 : ℝ), (-25 / 24 : ℝ) * b + (1 / 2 : ℝ), (-25 / 24 : ℝ) * b + (1 / 2 : ℝ), (-25 / 24 : ℝ) * b + (1 / 2 : ℝ), (25 / 4 : ℝ) * a + (25 / 8 : ℝ) * b + (-27 / 4 : ℝ)], ?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i <;> simp only [Matrix.cons_val_zero', Matrix.cons_val_succ', Matrix.cons_val_fin_one] <;> linarith only [hq0, hq1, hq2, hq3]
  · norm_num [Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four, Matrix.head_cons, Matrix.tail_cons, Fin.sum_univ_succ, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] <;> ring
  · norm_num [Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four, Matrix.head_cons, Matrix.tail_cons, Fin.sum_univ_succ, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] <;> ring
  · norm_num [Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four, Matrix.head_cons, Matrix.tail_cons, Fin.sum_univ_succ, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] <;> ring
  · norm_num [Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four, Matrix.head_cons, Matrix.tail_cons, Fin.sum_univ_succ, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] <;> ring
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainGeometryFinal.LowCell5

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainGeometryFinal.LowCell5

set_option maxHeartbeats 0 in
private theorem tetra7 (a b m : ℝ)
    (hq0 : 0 ≤ (-25 / 3 : ℝ) * b + (4 : ℝ))
    (hq1 : 0 ≤ (-475 / 347 : ℝ) * a + (4100 / 1041 : ℝ) * b + (1250 / 347 : ℝ) * m + (-409 / 347 : ℝ))
    (hq2 : 0 ≤ (-25 / 4 : ℝ) * a + (25 / 6 : ℝ) * b + (17 / 4 : ℝ))
    (hq3 : 0 ≤ (10575 / 1388 : ℝ) * a + (475 / 2082 : ℝ) * b + (-1250 / 347 : ℝ) * m + (-8427 / 1388 : ℝ))
    : ∃ w : Fin 8 → ℝ, (∀ i, 0 ≤ w i) ∧ (∑ i, w i) = 1 ∧
      (∑ i, w i * vertices i 0) = a ∧ (∑ i, w i * vertices i 1) = b ∧
      (∑ i, w i * vertices i 2) = m := by
  simp only [vertices]
  refine ⟨![(-25 / 24 : ℝ) * b + (1 / 2 : ℝ), (-25 / 24 : ℝ) * b + (1 / 2 : ℝ), (-25 / 4 : ℝ) * a + (25 / 8 : ℝ) * b + (19 / 4 : ℝ), (-25 / 24 : ℝ) * b + (1 / 2 : ℝ), (-25 / 24 : ℝ) * b + (1 / 2 : ℝ), (-25 / 24 : ℝ) * b + (1 / 2 : ℝ), (10575 / 1388 : ℝ) * a + (-6775 / 8328 : ℝ) * b + (-1250 / 347 : ℝ) * m + (-7733 / 1388 : ℝ), (-475 / 347 : ℝ) * a + (24125 / 8328 : ℝ) * b + (1250 / 347 : ℝ) * m + (-471 / 694 : ℝ)], ?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i <;> simp only [Matrix.cons_val_zero', Matrix.cons_val_succ', Matrix.cons_val_fin_one] <;> linarith only [hq0, hq1, hq2, hq3]
  · norm_num [Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four, Matrix.head_cons, Matrix.tail_cons, Fin.sum_univ_succ, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] <;> ring
  · norm_num [Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four, Matrix.head_cons, Matrix.tail_cons, Fin.sum_univ_succ, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] <;> ring
  · norm_num [Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four, Matrix.head_cons, Matrix.tail_cons, Fin.sum_univ_succ, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] <;> ring
  · norm_num [Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four, Matrix.head_cons, Matrix.tail_cons, Fin.sum_univ_succ, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] <;> ring
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainGeometryFinal.LowCell5

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainGeometryFinal.LowCell5

set_option maxHeartbeats 0 in
private theorem tetra8 (a b m : ℝ)
    (hq0 : 0 ≤ (-1250 / 221 : ℝ) * m + (575 / 221 : ℝ))
    (hq1 : 0 ≤ (25 / 4 : ℝ) * a + (625 / 221 : ℝ) * m + (-5791 / 884 : ℝ))
    (hq2 : 0 ≤ (-25 / 4 : ℝ) * a + (25 / 6 : ℝ) * b + (17 / 4 : ℝ))
    (hq3 : 0 ≤ (-25 / 6 : ℝ) * b + (625 / 221 : ℝ) * m + (309 / 442 : ℝ))
    : ∃ w : Fin 8 → ℝ, (∀ i, 0 ≤ w i) ∧ (∑ i, w i) = 1 ∧
      (∑ i, w i * vertices i 0) = a ∧ (∑ i, w i * vertices i 1) = b ∧
      (∑ i, w i * vertices i 2) = m := by
  simp only [vertices]
  refine ⟨![(-625 / 884 : ℝ) * m + (575 / 1768 : ℝ), (-25 / 6 : ℝ) * b + (1875 / 884 : ℝ) * m + (1811 / 1768 : ℝ), (-625 / 884 : ℝ) * m + (575 / 1768 : ℝ), (-25 / 4 : ℝ) * a + (25 / 6 : ℝ) * b + (-625 / 884 : ℝ) * m + (8089 / 1768 : ℝ), (-625 / 884 : ℝ) * m + (575 / 1768 : ℝ), (-625 / 884 : ℝ) * m + (575 / 1768 : ℝ), (-625 / 884 : ℝ) * m + (575 / 1768 : ℝ), (25 / 4 : ℝ) * a + (1875 / 884 : ℝ) * m + (-11007 / 1768 : ℝ)], ?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i <;> simp only [Matrix.cons_val_zero', Matrix.cons_val_succ', Matrix.cons_val_fin_one] <;> linarith only [hq0, hq1, hq2, hq3]
  · norm_num [Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four, Matrix.head_cons, Matrix.tail_cons, Fin.sum_univ_succ, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] <;> ring
  · norm_num [Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four, Matrix.head_cons, Matrix.tail_cons, Fin.sum_univ_succ, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] <;> ring
  · norm_num [Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four, Matrix.head_cons, Matrix.tail_cons, Fin.sum_univ_succ, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] <;> ring
  · norm_num [Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four, Matrix.head_cons, Matrix.tail_cons, Fin.sum_univ_succ, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] <;> ring
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainGeometryFinal.LowCell5

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainGeometryFinal.LowCell5

set_option maxHeartbeats 0 in
private theorem tetra9 (a b m : ℝ)
    (hq0 : 0 ≤ (-1250 / 221 : ℝ) * m + (575 / 221 : ℝ))
    (hq1 : 0 ≤ (25 / 6 : ℝ) * b + (625 / 221 : ℝ) * m + (-1017 / 442 : ℝ))
    (hq2 : 0 ≤ (-25 / 4 : ℝ) * a + (625 / 221 : ℝ) * m + (4375 / 884 : ℝ))
    (hq3 : 0 ≤ (25 / 4 : ℝ) * a + (-25 / 6 : ℝ) * b + (-17 / 4 : ℝ))
    : ∃ w : Fin 8 → ℝ, (∀ i, 0 ≤ w i) ∧ (∑ i, w i) = 1 ∧
      (∑ i, w i * vertices i 0) = a ∧ (∑ i, w i * vertices i 1) = b ∧
      (∑ i, w i * vertices i 2) = m := by
  simp only [vertices]
  refine ⟨![(-625 / 884 : ℝ) * m + (575 / 1768 : ℝ), (-25 / 4 : ℝ) * a + (1875 / 884 : ℝ) * m + (9325 / 1768 : ℝ), (-625 / 884 : ℝ) * m + (575 / 1768 : ℝ), (-625 / 884 : ℝ) * m + (575 / 1768 : ℝ), (-625 / 884 : ℝ) * m + (575 / 1768 : ℝ), (25 / 4 : ℝ) * a + (-25 / 6 : ℝ) * b + (-625 / 884 : ℝ) * m + (-6939 / 1768 : ℝ), (-625 / 884 : ℝ) * m + (575 / 1768 : ℝ), (25 / 6 : ℝ) * b + (1875 / 884 : ℝ) * m + (-3493 / 1768 : ℝ)], ?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i <;> simp only [Matrix.cons_val_zero', Matrix.cons_val_succ', Matrix.cons_val_fin_one] <;> linarith only [hq0, hq1, hq2, hq3]
  · norm_num [Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four, Matrix.head_cons, Matrix.tail_cons, Fin.sum_univ_succ, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] <;> ring
  · norm_num [Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four, Matrix.head_cons, Matrix.tail_cons, Fin.sum_univ_succ, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] <;> ring
  · norm_num [Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four, Matrix.head_cons, Matrix.tail_cons, Fin.sum_univ_succ, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] <;> ring
  · norm_num [Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four, Matrix.head_cons, Matrix.tail_cons, Fin.sum_univ_succ, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] <;> ring
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainGeometryFinal.LowCell5

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainGeometryFinal.LowCell5

set_option maxHeartbeats 0 in
private theorem tetra10 (a b m : ℝ)
    (hq0 : 0 ≤ (-475 / 221 : ℝ) * a + (-475 / 221 : ℝ) * b + (1250 / 221 : ℝ) * m + (475 / 221 : ℝ))
    (hq1 : 0 ≤ (-4575 / 884 : ℝ) * a + (475 / 442 : ℝ) * b + (-625 / 221 : ℝ) * m + (4575 / 884 : ℝ))
    (hq2 : 0 ≤ (25 / 4 : ℝ) * a + (25 / 6 : ℝ) * b + (-29 / 4 : ℝ))
    (hq3 : 0 ≤ (475 / 442 : ℝ) * a + (-2050 / 663 : ℝ) * b + (-625 / 221 : ℝ) * m + (409 / 442 : ℝ))
    : ∃ w : Fin 8 → ℝ, (∀ i, 0 ≤ w i) ∧ (∑ i, w i) = 1 ∧
      (∑ i, w i * vertices i 0) = a ∧ (∑ i, w i * vertices i 1) = b ∧
      (∑ i, w i * vertices i 2) = m := by
  simp only [vertices]
  refine ⟨![(-475 / 1768 : ℝ) * a + (-475 / 1768 : ℝ) * b + (625 / 884 : ℝ) * m + (475 / 1768 : ℝ), (-475 / 1768 : ℝ) * a + (-475 / 1768 : ℝ) * b + (625 / 884 : ℝ) * m + (475 / 1768 : ℝ), (-9625 / 1768 : ℝ) * a + (1425 / 1768 : ℝ) * b + (-1875 / 884 : ℝ) * m + (9625 / 1768 : ℝ), (-475 / 1768 : ℝ) * a + (-475 / 1768 : ℝ) * b + (625 / 884 : ℝ) * m + (475 / 1768 : ℝ), (1425 / 1768 : ℝ) * a + (-17825 / 5304 : ℝ) * b + (-1875 / 884 : ℝ) * m + (2111 / 1768 : ℝ), (-475 / 1768 : ℝ) * a + (-475 / 1768 : ℝ) * b + (625 / 884 : ℝ) * m + (475 / 1768 : ℝ), (10575 / 1768 : ℝ) * a + (20675 / 5304 : ℝ) * b + (625 / 884 : ℝ) * m + (-12343 / 1768 : ℝ), (-475 / 1768 : ℝ) * a + (-475 / 1768 : ℝ) * b + (625 / 884 : ℝ) * m + (475 / 1768 : ℝ)], ?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i <;> simp only [Matrix.cons_val_zero', Matrix.cons_val_succ', Matrix.cons_val_fin_one] <;> linarith only [hq0, hq1, hq2, hq3]
  · norm_num [Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four, Matrix.head_cons, Matrix.tail_cons, Fin.sum_univ_succ, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] <;> ring
  · norm_num [Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four, Matrix.head_cons, Matrix.tail_cons, Fin.sum_univ_succ, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] <;> ring
  · norm_num [Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four, Matrix.head_cons, Matrix.tail_cons, Fin.sum_univ_succ, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] <;> ring
  · norm_num [Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four, Matrix.head_cons, Matrix.tail_cons, Fin.sum_univ_succ, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] <;> ring
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainGeometryFinal.LowCell5

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainGeometryFinal.LowCell5

set_option maxHeartbeats 0 in
private theorem tetra11 (a b m : ℝ)
    (hq0 : 0 ≤ (-475 / 221 : ℝ) * a + (-475 / 221 : ℝ) * b + (1250 / 221 : ℝ) * m + (475 / 221 : ℝ))
    (hq1 : 0 ≤ (475 / 442 : ℝ) * a + (3475 / 663 : ℝ) * b + (-625 / 221 : ℝ) * m + (-917 / 442 : ℝ))
    (hq2 : 0 ≤ (6475 / 884 : ℝ) * a + (475 / 442 : ℝ) * b + (-625 / 221 : ℝ) * m + (-5591 / 884 : ℝ))
    (hq3 : 0 ≤ (-25 / 4 : ℝ) * a + (-25 / 6 : ℝ) * b + (29 / 4 : ℝ))
    : ∃ w : Fin 8 → ℝ, (∀ i, 0 ≤ w i) ∧ (∑ i, w i) = 1 ∧
      (∑ i, w i * vertices i 0) = a ∧ (∑ i, w i * vertices i 1) = b ∧
      (∑ i, w i * vertices i 2) = m := by
  simp only [vertices]
  refine ⟨![(-11525 / 1768 : ℝ) * a + (-23525 / 5304 : ℝ) * b + (625 / 884 : ℝ) * m + (13293 / 1768 : ℝ), (-475 / 1768 : ℝ) * a + (-475 / 1768 : ℝ) * b + (625 / 884 : ℝ) * m + (475 / 1768 : ℝ), (1425 / 1768 : ℝ) * a + (26375 / 5304 : ℝ) * b + (-1875 / 884 : ℝ) * m + (-3193 / 1768 : ℝ), (-475 / 1768 : ℝ) * a + (-475 / 1768 : ℝ) * b + (625 / 884 : ℝ) * m + (475 / 1768 : ℝ), (12475 / 1768 : ℝ) * a + (1425 / 1768 : ℝ) * b + (-1875 / 884 : ℝ) * m + (-10707 / 1768 : ℝ), (-475 / 1768 : ℝ) * a + (-475 / 1768 : ℝ) * b + (625 / 884 : ℝ) * m + (475 / 1768 : ℝ), (-475 / 1768 : ℝ) * a + (-475 / 1768 : ℝ) * b + (625 / 884 : ℝ) * m + (475 / 1768 : ℝ), (-475 / 1768 : ℝ) * a + (-475 / 1768 : ℝ) * b + (625 / 884 : ℝ) * m + (475 / 1768 : ℝ)], ?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i <;> simp only [Matrix.cons_val_zero', Matrix.cons_val_succ', Matrix.cons_val_fin_one] <;> linarith only [hq0, hq1, hq2, hq3]
  · norm_num [Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four, Matrix.head_cons, Matrix.tail_cons, Fin.sum_univ_succ, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] <;> ring
  · norm_num [Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four, Matrix.head_cons, Matrix.tail_cons, Fin.sum_univ_succ, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] <;> ring
  · norm_num [Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four, Matrix.head_cons, Matrix.tail_cons, Fin.sum_univ_succ, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] <;> ring
  · norm_num [Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four, Matrix.head_cons, Matrix.tail_cons, Fin.sum_univ_succ, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] <;> ring
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainGeometryFinal.LowCell5

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainGeometryFinal.LowCell5

set_option maxHeartbeats 0 in
theorem _root_.solution (a b m : ℝ)
    (h0 : (21 / 25 : ℝ) ≤ (1 : ℝ) * a + (0 : ℝ))
    (h1 : (-1 : ℝ) ≤ (-1 : ℝ) * a + (0 : ℝ))
    (h2 : (6 / 25 : ℝ) ≤ (1 : ℝ) * b + (0 : ℝ))
    (h3 : (-12 / 25 : ℝ) ≤ (-1 : ℝ) * b + (0 : ℝ))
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
  by_cases hs1 : 0 ≤ (-25 / 4 : ℝ) * a + (25 / 6 : ℝ) * b + (17 / 4 : ℝ)
  ·
    by_cases hs2 : 0 ≤ (-2375 / 2148 : ℝ) * a + (-25 / 6 : ℝ) * b + (1250 / 537 : ℝ) * m + (3991 / 2148 : ℝ)
    ·
      by_cases hs3 : 0 ≤ (-5525 / 1074 : ℝ) * a + (-1250 / 537 : ℝ) * m + (5791 / 1074 : ℝ)
      ·
        have hq0 : 0 ≤ (25 / 2 : ℝ) * a + (-21 / 2 : ℝ) := by first | assumption | linarith
        have hq1 : 0 ≤ (-25 / 4 : ℝ) * a + (25 / 6 : ℝ) * b + (17 / 4 : ℝ) := by first | assumption | linarith
        have hq2 : 0 ≤ (-2375 / 2148 : ℝ) * a + (-25 / 6 : ℝ) * b + (1250 / 537 : ℝ) * m + (3991 / 2148 : ℝ) := by first | assumption | linarith
        have hq3 : 0 ≤ (-5525 / 1074 : ℝ) * a + (-1250 / 537 : ℝ) * m + (5791 / 1074 : ℝ) := by first | assumption | linarith
        exact tetra0 a b m hq0 hq1 hq2 hq3
      ·
        have hq0 : 0 ≤ (-1250 / 221 : ℝ) * m + (575 / 221 : ℝ) := by first | assumption | linarith
        have hq1 : 0 ≤ (25 / 4 : ℝ) * a + (625 / 221 : ℝ) * m + (-5791 / 884 : ℝ) := by first | assumption | linarith
        have hq2 : 0 ≤ (-25 / 4 : ℝ) * a + (25 / 6 : ℝ) * b + (17 / 4 : ℝ) := by first | assumption | linarith
        have hq3 : 0 ≤ (-25 / 6 : ℝ) * b + (625 / 221 : ℝ) * m + (309 / 442 : ℝ) := by first | assumption | linarith
        exact tetra8 a b m hq0 hq1 hq2 hq3
    ·
      by_cases hs6 : 0 ≤ (-6475 / 846 : ℝ) * a + (-475 / 423 : ℝ) * b + (1250 / 423 : ℝ) * m + (5591 / 846 : ℝ)
      ·
        by_cases hs7 : 0 ≤ (-25 / 4 : ℝ) * a + (-25 / 6 : ℝ) * b + (29 / 4 : ℝ)
        ·
          have hq0 : 0 ≤ (25 / 2 : ℝ) * a + (-21 / 2 : ℝ) := by first | assumption | linarith
          have hq1 : 0 ≤ (-6475 / 846 : ℝ) * a + (-475 / 423 : ℝ) * b + (1250 / 423 : ℝ) * m + (5591 / 846 : ℝ) := by first | assumption | linarith
          have hq2 : 0 ≤ (-25 / 4 : ℝ) * a + (-25 / 6 : ℝ) * b + (29 / 4 : ℝ) := by first | assumption | linarith
          have hq3 : 0 ≤ (2375 / 1692 : ℝ) * a + (4475 / 846 : ℝ) * b + (-1250 / 423 : ℝ) * m + (-3991 / 1692 : ℝ) := by first | assumption | linarith
          exact tetra1 a b m hq0 hq1 hq2 hq3
        ·
          by_cases hs9 : 0 ≤ (475 / 1844 : ℝ) * a + (-25 / 6 : ℝ) * b + (1250 / 461 : ℝ) * m + (913 / 1844 : ℝ)
          ·
            have hq0 : 0 ≤ (-1250 / 221 : ℝ) * m + (575 / 221 : ℝ) := by first | assumption | linarith
            have hq1 : 0 ≤ (25 / 4 : ℝ) * a + (625 / 221 : ℝ) * m + (-5791 / 884 : ℝ) := by first | assumption | linarith
            have hq2 : 0 ≤ (-25 / 4 : ℝ) * a + (25 / 6 : ℝ) * b + (17 / 4 : ℝ) := by first | assumption | linarith
            have hq3 : 0 ≤ (-25 / 6 : ℝ) * b + (625 / 221 : ℝ) * m + (309 / 442 : ℝ) := by first | assumption | linarith
            exact tetra8 a b m hq0 hq1 hq2 hq3
          ·
            by_cases hs11 : 0 ≤ (4575 / 694 : ℝ) * a + (-475 / 347 : ℝ) * b + (1250 / 347 : ℝ) * m + (-4575 / 694 : ℝ)
            ·
              by_cases hs12 : 0 ≤ (25 / 4 : ℝ) * a + (-25 / 6 : ℝ) * b + (-17 / 4 : ℝ)
              ·
                have hq0 : 0 ≤ (-25 / 2 : ℝ) * a + (25 / 2 : ℝ) := by first | assumption | linarith
                have hq1 : 0 ≤ (4575 / 694 : ℝ) * a + (-475 / 347 : ℝ) * b + (1250 / 347 : ℝ) * m + (-4575 / 694 : ℝ) := by first | assumption | linarith
                have hq2 : 0 ≤ (25 / 4 : ℝ) * a + (-25 / 6 : ℝ) * b + (-17 / 4 : ℝ) := by first | assumption | linarith
                have hq3 : 0 ≤ (-475 / 1388 : ℝ) * a + (11525 / 2082 : ℝ) * b + (-1250 / 347 : ℝ) * m + (-913 / 1388 : ℝ) := by first | assumption | linarith
                exact tetra3 a b m hq0 hq1 hq2 hq3
              ·
                by_cases hs14 : 0 ≤ (25 / 4 : ℝ) * a + (-25 / 6 : ℝ) * b + (-17 / 4 : ℝ)
                ·
                  have hq0 : 0 ≤ (25 / 3 : ℝ) * b + (-2 : ℝ) := by first | assumption | linarith
                  have hq1 : 0 ≤ (25 / 4 : ℝ) * a + (-25 / 6 : ℝ) * b + (-17 / 4 : ℝ) := by first | assumption | linarith
                  have hq2 : 0 ≤ (-25 / 4 : ℝ) * a + (-2375 / 3222 : ℝ) * b + (1250 / 537 : ℝ) * m + (3835 / 716 : ℝ) := by first | assumption | linarith
                  have hq3 : 0 ≤ (-5525 / 1611 : ℝ) * b + (-1250 / 537 : ℝ) * m + (339 / 179 : ℝ) := by first | assumption | linarith
                  exact tetra4 a b m hq0 hq1 hq2 hq3
                ·
                  by_cases hs16 : 0 ≤ (-475 / 461 : ℝ) * a + (-6950 / 1383 : ℝ) * b + (1250 / 461 : ℝ) * m + (917 / 461 : ℝ)
                  ·
                    have hq0 : 0 ≤ (25 / 3 : ℝ) * b + (-2 : ℝ) := by first | assumption | linarith
                    have hq1 : 0 ≤ (-475 / 461 : ℝ) * a + (-6950 / 1383 : ℝ) * b + (1250 / 461 : ℝ) * m + (917 / 461 : ℝ) := by first | assumption | linarith
                    have hq2 : 0 ≤ (-25 / 4 : ℝ) * a + (-25 / 6 : ℝ) * b + (29 / 4 : ℝ) := by first | assumption | linarith
                    have hq3 : 0 ≤ (13425 / 1844 : ℝ) * a + (2375 / 2766 : ℝ) * b + (-1250 / 461 : ℝ) * m + (-11505 / 1844 : ℝ) := by first | assumption | linarith
                    exact tetra5 a b m hq0 hq1 hq2 hq3
                  ·
                    by_cases hs18 : 0 ≤ (5525 / 1269 : ℝ) * b + (-1250 / 423 : ℝ) * m + (-103 / 141 : ℝ)
                    ·
                      have hq0 : 0 ≤ (-25 / 3 : ℝ) * b + (4 : ℝ) := by first | assumption | linarith
                      have hq1 : 0 ≤ (25 / 4 : ℝ) * a + (25 / 6 : ℝ) * b + (-29 / 4 : ℝ) := by first | assumption | linarith
                      have hq2 : 0 ≤ (-25 / 4 : ℝ) * a + (-475 / 2538 : ℝ) * b + (1250 / 423 : ℝ) * m + (2809 / 564 : ℝ) := by first | assumption | linarith
                      have hq3 : 0 ≤ (5525 / 1269 : ℝ) * b + (-1250 / 423 : ℝ) * m + (-103 / 141 : ℝ) := by first | assumption | linarith
                      exact tetra6 a b m hq0 hq1 hq2 hq3
                    ·
                      have hq0 : 0 ≤ (-1250 / 221 : ℝ) * m + (575 / 221 : ℝ) := by first | assumption | linarith
                      have hq1 : 0 ≤ (25 / 4 : ℝ) * a + (625 / 221 : ℝ) * m + (-5791 / 884 : ℝ) := by first | assumption | linarith
                      have hq2 : 0 ≤ (-25 / 4 : ℝ) * a + (25 / 6 : ℝ) * b + (17 / 4 : ℝ) := by first | assumption | linarith
                      have hq3 : 0 ≤ (-25 / 6 : ℝ) * b + (625 / 221 : ℝ) * m + (309 / 442 : ℝ) := by first | assumption | linarith
                      exact tetra8 a b m hq0 hq1 hq2 hq3
            ·
              by_cases hs21 : 0 ≤ (25 / 4 : ℝ) * a + (-25 / 6 : ℝ) * b + (-17 / 4 : ℝ)
              ·
                have hq0 : 0 ≤ (25 / 3 : ℝ) * b + (-2 : ℝ) := by first | assumption | linarith
                have hq1 : 0 ≤ (25 / 4 : ℝ) * a + (-25 / 6 : ℝ) * b + (-17 / 4 : ℝ) := by first | assumption | linarith
                have hq2 : 0 ≤ (-25 / 4 : ℝ) * a + (-2375 / 3222 : ℝ) * b + (1250 / 537 : ℝ) * m + (3835 / 716 : ℝ) := by first | assumption | linarith
                have hq3 : 0 ≤ (-5525 / 1611 : ℝ) * b + (-1250 / 537 : ℝ) * m + (339 / 179 : ℝ) := by first | assumption | linarith
                exact tetra4 a b m hq0 hq1 hq2 hq3
              ·
                by_cases hs23 : 0 ≤ (-475 / 461 : ℝ) * a + (-6950 / 1383 : ℝ) * b + (1250 / 461 : ℝ) * m + (917 / 461 : ℝ)
                ·
                  have hq0 : 0 ≤ (25 / 3 : ℝ) * b + (-2 : ℝ) := by first | assumption | linarith
                  have hq1 : 0 ≤ (-475 / 461 : ℝ) * a + (-6950 / 1383 : ℝ) * b + (1250 / 461 : ℝ) * m + (917 / 461 : ℝ) := by first | assumption | linarith
                  have hq2 : 0 ≤ (-25 / 4 : ℝ) * a + (-25 / 6 : ℝ) * b + (29 / 4 : ℝ) := by first | assumption | linarith
                  have hq3 : 0 ≤ (13425 / 1844 : ℝ) * a + (2375 / 2766 : ℝ) * b + (-1250 / 461 : ℝ) * m + (-11505 / 1844 : ℝ) := by first | assumption | linarith
                  exact tetra5 a b m hq0 hq1 hq2 hq3
                ·
                  by_cases hs25 : 0 ≤ (5525 / 1269 : ℝ) * b + (-1250 / 423 : ℝ) * m + (-103 / 141 : ℝ)
                  ·
                    have hq0 : 0 ≤ (-25 / 3 : ℝ) * b + (4 : ℝ) := by first | assumption | linarith
                    have hq1 : 0 ≤ (25 / 4 : ℝ) * a + (25 / 6 : ℝ) * b + (-29 / 4 : ℝ) := by first | assumption | linarith
                    have hq2 : 0 ≤ (-25 / 4 : ℝ) * a + (-475 / 2538 : ℝ) * b + (1250 / 423 : ℝ) * m + (2809 / 564 : ℝ) := by first | assumption | linarith
                    have hq3 : 0 ≤ (5525 / 1269 : ℝ) * b + (-1250 / 423 : ℝ) * m + (-103 / 141 : ℝ) := by first | assumption | linarith
                    exact tetra6 a b m hq0 hq1 hq2 hq3
                  ·
                    have hq0 : 0 ≤ (-1250 / 221 : ℝ) * m + (575 / 221 : ℝ) := by first | assumption | linarith
                    have hq1 : 0 ≤ (25 / 4 : ℝ) * a + (625 / 221 : ℝ) * m + (-5791 / 884 : ℝ) := by first | assumption | linarith
                    have hq2 : 0 ≤ (-25 / 4 : ℝ) * a + (25 / 6 : ℝ) * b + (17 / 4 : ℝ) := by first | assumption | linarith
                    have hq3 : 0 ≤ (-25 / 6 : ℝ) * b + (625 / 221 : ℝ) * m + (309 / 442 : ℝ) := by first | assumption | linarith
                    exact tetra8 a b m hq0 hq1 hq2 hq3
      ·
        by_cases hs28 : 0 ≤ (25 / 4 : ℝ) * a + (25 / 6 : ℝ) * b + (-29 / 4 : ℝ)
        ·
          by_cases hs29 : 0 ≤ (475 / 1844 : ℝ) * a + (-25 / 6 : ℝ) * b + (1250 / 461 : ℝ) * m + (913 / 1844 : ℝ)
          ·
            have hq0 : 0 ≤ (-1250 / 221 : ℝ) * m + (575 / 221 : ℝ) := by first | assumption | linarith
            have hq1 : 0 ≤ (25 / 4 : ℝ) * a + (625 / 221 : ℝ) * m + (-5791 / 884 : ℝ) := by first | assumption | linarith
            have hq2 : 0 ≤ (-25 / 4 : ℝ) * a + (25 / 6 : ℝ) * b + (17 / 4 : ℝ) := by first | assumption | linarith
            have hq3 : 0 ≤ (-25 / 6 : ℝ) * b + (625 / 221 : ℝ) * m + (309 / 442 : ℝ) := by first | assumption | linarith
            exact tetra8 a b m hq0 hq1 hq2 hq3
          ·
            by_cases hs31 : 0 ≤ (4575 / 694 : ℝ) * a + (-475 / 347 : ℝ) * b + (1250 / 347 : ℝ) * m + (-4575 / 694 : ℝ)
            ·
              by_cases hs32 : 0 ≤ (25 / 4 : ℝ) * a + (-25 / 6 : ℝ) * b + (-17 / 4 : ℝ)
              ·
                have hq0 : 0 ≤ (-25 / 2 : ℝ) * a + (25 / 2 : ℝ) := by first | assumption | linarith
                have hq1 : 0 ≤ (4575 / 694 : ℝ) * a + (-475 / 347 : ℝ) * b + (1250 / 347 : ℝ) * m + (-4575 / 694 : ℝ) := by first | assumption | linarith
                have hq2 : 0 ≤ (25 / 4 : ℝ) * a + (-25 / 6 : ℝ) * b + (-17 / 4 : ℝ) := by first | assumption | linarith
                have hq3 : 0 ≤ (-475 / 1388 : ℝ) * a + (11525 / 2082 : ℝ) * b + (-1250 / 347 : ℝ) * m + (-913 / 1388 : ℝ) := by first | assumption | linarith
                exact tetra3 a b m hq0 hq1 hq2 hq3
              ·
                by_cases hs34 : 0 ≤ (25 / 4 : ℝ) * a + (-25 / 6 : ℝ) * b + (-17 / 4 : ℝ)
                ·
                  have hq0 : 0 ≤ (-25 / 3 : ℝ) * b + (4 : ℝ) := by first | assumption | linarith
                  have hq1 : 0 ≤ (-475 / 347 : ℝ) * a + (4100 / 1041 : ℝ) * b + (1250 / 347 : ℝ) * m + (-409 / 347 : ℝ) := by first | assumption | linarith
                  have hq2 : 0 ≤ (-25 / 4 : ℝ) * a + (25 / 6 : ℝ) * b + (17 / 4 : ℝ) := by first | assumption | linarith
                  have hq3 : 0 ≤ (10575 / 1388 : ℝ) * a + (475 / 2082 : ℝ) * b + (-1250 / 347 : ℝ) * m + (-8427 / 1388 : ℝ) := by first | assumption | linarith
                  exact tetra7 a b m hq0 hq1 hq2 hq3
                ·
                  by_cases hs36 : 0 ≤ (-475 / 461 : ℝ) * a + (-6950 / 1383 : ℝ) * b + (1250 / 461 : ℝ) * m + (917 / 461 : ℝ)
                  ·
                    have hq0 : 0 ≤ (25 / 3 : ℝ) * b + (-2 : ℝ) := by first | assumption | linarith
                    have hq1 : 0 ≤ (-475 / 461 : ℝ) * a + (-6950 / 1383 : ℝ) * b + (1250 / 461 : ℝ) * m + (917 / 461 : ℝ) := by first | assumption | linarith
                    have hq2 : 0 ≤ (-25 / 4 : ℝ) * a + (-25 / 6 : ℝ) * b + (29 / 4 : ℝ) := by first | assumption | linarith
                    have hq3 : 0 ≤ (13425 / 1844 : ℝ) * a + (2375 / 2766 : ℝ) * b + (-1250 / 461 : ℝ) * m + (-11505 / 1844 : ℝ) := by first | assumption | linarith
                    exact tetra5 a b m hq0 hq1 hq2 hq3
                  ·
                    by_cases hs38 : 0 ≤ (-25 / 4 : ℝ) * a + (-475 / 2538 : ℝ) * b + (1250 / 423 : ℝ) * m + (2809 / 564 : ℝ)
                    ·
                      by_cases hs39 : 0 ≤ (5525 / 1269 : ℝ) * b + (-1250 / 423 : ℝ) * m + (-103 / 141 : ℝ)
                      ·
                        have hq0 : 0 ≤ (-25 / 3 : ℝ) * b + (4 : ℝ) := by first | assumption | linarith
                        have hq1 : 0 ≤ (25 / 4 : ℝ) * a + (25 / 6 : ℝ) * b + (-29 / 4 : ℝ) := by first | assumption | linarith
                        have hq2 : 0 ≤ (-25 / 4 : ℝ) * a + (-475 / 2538 : ℝ) * b + (1250 / 423 : ℝ) * m + (2809 / 564 : ℝ) := by first | assumption | linarith
                        have hq3 : 0 ≤ (5525 / 1269 : ℝ) * b + (-1250 / 423 : ℝ) * m + (-103 / 141 : ℝ) := by first | assumption | linarith
                        exact tetra6 a b m hq0 hq1 hq2 hq3
                      ·
                        have hq0 : 0 ≤ (-1250 / 221 : ℝ) * m + (575 / 221 : ℝ) := by first | assumption | linarith
                        have hq1 : 0 ≤ (25 / 4 : ℝ) * a + (625 / 221 : ℝ) * m + (-5791 / 884 : ℝ) := by first | assumption | linarith
                        have hq2 : 0 ≤ (-25 / 4 : ℝ) * a + (25 / 6 : ℝ) * b + (17 / 4 : ℝ) := by first | assumption | linarith
                        have hq3 : 0 ≤ (-25 / 6 : ℝ) * b + (625 / 221 : ℝ) * m + (309 / 442 : ℝ) := by first | assumption | linarith
                        exact tetra8 a b m hq0 hq1 hq2 hq3
                    ·
                      have hq0 : 0 ≤ (-25 / 3 : ℝ) * b + (4 : ℝ) := by first | assumption | linarith
                      have hq1 : 0 ≤ (-475 / 347 : ℝ) * a + (4100 / 1041 : ℝ) * b + (1250 / 347 : ℝ) * m + (-409 / 347 : ℝ) := by first | assumption | linarith
                      have hq2 : 0 ≤ (-25 / 4 : ℝ) * a + (25 / 6 : ℝ) * b + (17 / 4 : ℝ) := by first | assumption | linarith
                      have hq3 : 0 ≤ (10575 / 1388 : ℝ) * a + (475 / 2082 : ℝ) * b + (-1250 / 347 : ℝ) * m + (-8427 / 1388 : ℝ) := by first | assumption | linarith
                      exact tetra7 a b m hq0 hq1 hq2 hq3
            ·
              by_cases hs43 : 0 ≤ (25 / 4 : ℝ) * a + (-25 / 6 : ℝ) * b + (-17 / 4 : ℝ)
              ·
                have hq0 : 0 ≤ (-475 / 221 : ℝ) * a + (-475 / 221 : ℝ) * b + (1250 / 221 : ℝ) * m + (475 / 221 : ℝ) := by first | assumption | linarith
                have hq1 : 0 ≤ (-4575 / 884 : ℝ) * a + (475 / 442 : ℝ) * b + (-625 / 221 : ℝ) * m + (4575 / 884 : ℝ) := by first | assumption | linarith
                have hq2 : 0 ≤ (25 / 4 : ℝ) * a + (25 / 6 : ℝ) * b + (-29 / 4 : ℝ) := by first | assumption | linarith
                have hq3 : 0 ≤ (475 / 442 : ℝ) * a + (-2050 / 663 : ℝ) * b + (-625 / 221 : ℝ) * m + (409 / 442 : ℝ) := by first | assumption | linarith
                exact tetra10 a b m hq0 hq1 hq2 hq3
              ·
                by_cases hs45 : 0 ≤ (-475 / 461 : ℝ) * a + (-6950 / 1383 : ℝ) * b + (1250 / 461 : ℝ) * m + (917 / 461 : ℝ)
                ·
                  have hq0 : 0 ≤ (25 / 3 : ℝ) * b + (-2 : ℝ) := by first | assumption | linarith
                  have hq1 : 0 ≤ (-475 / 461 : ℝ) * a + (-6950 / 1383 : ℝ) * b + (1250 / 461 : ℝ) * m + (917 / 461 : ℝ) := by first | assumption | linarith
                  have hq2 : 0 ≤ (-25 / 4 : ℝ) * a + (-25 / 6 : ℝ) * b + (29 / 4 : ℝ) := by first | assumption | linarith
                  have hq3 : 0 ≤ (13425 / 1844 : ℝ) * a + (2375 / 2766 : ℝ) * b + (-1250 / 461 : ℝ) * m + (-11505 / 1844 : ℝ) := by first | assumption | linarith
                  exact tetra5 a b m hq0 hq1 hq2 hq3
                ·
                  by_cases hs47 : 0 ≤ (-25 / 4 : ℝ) * a + (-475 / 2538 : ℝ) * b + (1250 / 423 : ℝ) * m + (2809 / 564 : ℝ)
                  ·
                    have hq0 : 0 ≤ (-25 / 3 : ℝ) * b + (4 : ℝ) := by first | assumption | linarith
                    have hq1 : 0 ≤ (25 / 4 : ℝ) * a + (25 / 6 : ℝ) * b + (-29 / 4 : ℝ) := by first | assumption | linarith
                    have hq2 : 0 ≤ (-25 / 4 : ℝ) * a + (-475 / 2538 : ℝ) * b + (1250 / 423 : ℝ) * m + (2809 / 564 : ℝ) := by first | assumption | linarith
                    have hq3 : 0 ≤ (5525 / 1269 : ℝ) * b + (-1250 / 423 : ℝ) * m + (-103 / 141 : ℝ) := by first | assumption | linarith
                    exact tetra6 a b m hq0 hq1 hq2 hq3
                  ·
                    by_cases hs49 : 0 ≤ (-475 / 347 : ℝ) * a + (4100 / 1041 : ℝ) * b + (1250 / 347 : ℝ) * m + (-409 / 347 : ℝ)
                    ·
                      have hq0 : 0 ≤ (-25 / 3 : ℝ) * b + (4 : ℝ) := by first | assumption | linarith
                      have hq1 : 0 ≤ (-475 / 347 : ℝ) * a + (4100 / 1041 : ℝ) * b + (1250 / 347 : ℝ) * m + (-409 / 347 : ℝ) := by first | assumption | linarith
                      have hq2 : 0 ≤ (-25 / 4 : ℝ) * a + (25 / 6 : ℝ) * b + (17 / 4 : ℝ) := by first | assumption | linarith
                      have hq3 : 0 ≤ (10575 / 1388 : ℝ) * a + (475 / 2082 : ℝ) * b + (-1250 / 347 : ℝ) * m + (-8427 / 1388 : ℝ) := by first | assumption | linarith
                      exact tetra7 a b m hq0 hq1 hq2 hq3
                    ·
                      have hq0 : 0 ≤ (-475 / 221 : ℝ) * a + (-475 / 221 : ℝ) * b + (1250 / 221 : ℝ) * m + (475 / 221 : ℝ) := by first | assumption | linarith
                      have hq1 : 0 ≤ (-4575 / 884 : ℝ) * a + (475 / 442 : ℝ) * b + (-625 / 221 : ℝ) * m + (4575 / 884 : ℝ) := by first | assumption | linarith
                      have hq2 : 0 ≤ (25 / 4 : ℝ) * a + (25 / 6 : ℝ) * b + (-29 / 4 : ℝ) := by first | assumption | linarith
                      have hq3 : 0 ≤ (475 / 442 : ℝ) * a + (-2050 / 663 : ℝ) * b + (-625 / 221 : ℝ) * m + (409 / 442 : ℝ) := by first | assumption | linarith
                      exact tetra10 a b m hq0 hq1 hq2 hq3
        ·
          have hq0 : 0 ≤ (-475 / 221 : ℝ) * a + (-475 / 221 : ℝ) * b + (1250 / 221 : ℝ) * m + (475 / 221 : ℝ) := by first | assumption | linarith
          have hq1 : 0 ≤ (475 / 442 : ℝ) * a + (3475 / 663 : ℝ) * b + (-625 / 221 : ℝ) * m + (-917 / 442 : ℝ) := by first | assumption | linarith
          have hq2 : 0 ≤ (6475 / 884 : ℝ) * a + (475 / 442 : ℝ) * b + (-625 / 221 : ℝ) * m + (-5591 / 884 : ℝ) := by first | assumption | linarith
          have hq3 : 0 ≤ (-25 / 4 : ℝ) * a + (-25 / 6 : ℝ) * b + (29 / 4 : ℝ) := by first | assumption | linarith
          exact tetra11 a b m hq0 hq1 hq2 hq3
  ·
    by_cases hs53 : 0 ≤ (-6475 / 846 : ℝ) * a + (-475 / 423 : ℝ) * b + (1250 / 423 : ℝ) * m + (5591 / 846 : ℝ)
    ·
      by_cases hs54 : 0 ≤ (-25 / 4 : ℝ) * a + (-25 / 6 : ℝ) * b + (29 / 4 : ℝ)
      ·
        by_cases hs55 : 0 ≤ (2375 / 1692 : ℝ) * a + (4475 / 846 : ℝ) * b + (-1250 / 423 : ℝ) * m + (-3991 / 1692 : ℝ)
        ·
          have hq0 : 0 ≤ (25 / 2 : ℝ) * a + (-21 / 2 : ℝ) := by first | assumption | linarith
          have hq1 : 0 ≤ (-6475 / 846 : ℝ) * a + (-475 / 423 : ℝ) * b + (1250 / 423 : ℝ) * m + (5591 / 846 : ℝ) := by first | assumption | linarith
          have hq2 : 0 ≤ (-25 / 4 : ℝ) * a + (-25 / 6 : ℝ) * b + (29 / 4 : ℝ) := by first | assumption | linarith
          have hq3 : 0 ≤ (2375 / 1692 : ℝ) * a + (4475 / 846 : ℝ) * b + (-1250 / 423 : ℝ) * m + (-3991 / 1692 : ℝ) := by first | assumption | linarith
          exact tetra1 a b m hq0 hq1 hq2 hq3
        ·
          by_cases hs57 : 0 ≤ (25 / 4 : ℝ) * a + (25 / 6 : ℝ) * b + (-29 / 4 : ℝ)
          ·
            by_cases hs58 : 0 ≤ (5525 / 922 : ℝ) * a + (-1250 / 461 : ℝ) * m + (-4375 / 922 : ℝ)
            ·
              have hq0 : 0 ≤ (-25 / 2 : ℝ) * a + (25 / 2 : ℝ) := by first | assumption | linarith
              have hq1 : 0 ≤ (25 / 4 : ℝ) * a + (25 / 6 : ℝ) * b + (-29 / 4 : ℝ) := by first | assumption | linarith
              have hq2 : 0 ≤ (475 / 1844 : ℝ) * a + (-25 / 6 : ℝ) * b + (1250 / 461 : ℝ) * m + (913 / 1844 : ℝ) := by first | assumption | linarith
              have hq3 : 0 ≤ (5525 / 922 : ℝ) * a + (-1250 / 461 : ℝ) * m + (-4375 / 922 : ℝ) := by first | assumption | linarith
              exact tetra2 a b m hq0 hq1 hq2 hq3
            ·
              have hq0 : 0 ≤ (-1250 / 221 : ℝ) * m + (575 / 221 : ℝ) := by first | assumption | linarith
              have hq1 : 0 ≤ (25 / 6 : ℝ) * b + (625 / 221 : ℝ) * m + (-1017 / 442 : ℝ) := by first | assumption | linarith
              have hq2 : 0 ≤ (-25 / 4 : ℝ) * a + (625 / 221 : ℝ) * m + (4375 / 884 : ℝ) := by first | assumption | linarith
              have hq3 : 0 ≤ (25 / 4 : ℝ) * a + (-25 / 6 : ℝ) * b + (-17 / 4 : ℝ) := by first | assumption | linarith
              exact tetra9 a b m hq0 hq1 hq2 hq3
          ·
            by_cases hs61 : 0 ≤ (4575 / 694 : ℝ) * a + (-475 / 347 : ℝ) * b + (1250 / 347 : ℝ) * m + (-4575 / 694 : ℝ)
            ·
              by_cases hs62 : 0 ≤ (-475 / 1388 : ℝ) * a + (11525 / 2082 : ℝ) * b + (-1250 / 347 : ℝ) * m + (-913 / 1388 : ℝ)
              ·
                have hq0 : 0 ≤ (-25 / 2 : ℝ) * a + (25 / 2 : ℝ) := by first | assumption | linarith
                have hq1 : 0 ≤ (4575 / 694 : ℝ) * a + (-475 / 347 : ℝ) * b + (1250 / 347 : ℝ) * m + (-4575 / 694 : ℝ) := by first | assumption | linarith
                have hq2 : 0 ≤ (25 / 4 : ℝ) * a + (-25 / 6 : ℝ) * b + (-17 / 4 : ℝ) := by first | assumption | linarith
                have hq3 : 0 ≤ (-475 / 1388 : ℝ) * a + (11525 / 2082 : ℝ) * b + (-1250 / 347 : ℝ) * m + (-913 / 1388 : ℝ) := by first | assumption | linarith
                exact tetra3 a b m hq0 hq1 hq2 hq3
              ·
                by_cases hs64 : 0 ≤ (-25 / 4 : ℝ) * a + (-2375 / 3222 : ℝ) * b + (1250 / 537 : ℝ) * m + (3835 / 716 : ℝ)
                ·
                  by_cases hs65 : 0 ≤ (-5525 / 1611 : ℝ) * b + (-1250 / 537 : ℝ) * m + (339 / 179 : ℝ)
                  ·
                    have hq0 : 0 ≤ (25 / 3 : ℝ) * b + (-2 : ℝ) := by first | assumption | linarith
                    have hq1 : 0 ≤ (25 / 4 : ℝ) * a + (-25 / 6 : ℝ) * b + (-17 / 4 : ℝ) := by first | assumption | linarith
                    have hq2 : 0 ≤ (-25 / 4 : ℝ) * a + (-2375 / 3222 : ℝ) * b + (1250 / 537 : ℝ) * m + (3835 / 716 : ℝ) := by first | assumption | linarith
                    have hq3 : 0 ≤ (-5525 / 1611 : ℝ) * b + (-1250 / 537 : ℝ) * m + (339 / 179 : ℝ) := by first | assumption | linarith
                    exact tetra4 a b m hq0 hq1 hq2 hq3
                  ·
                    have hq0 : 0 ≤ (-1250 / 221 : ℝ) * m + (575 / 221 : ℝ) := by first | assumption | linarith
                    have hq1 : 0 ≤ (25 / 6 : ℝ) * b + (625 / 221 : ℝ) * m + (-1017 / 442 : ℝ) := by first | assumption | linarith
                    have hq2 : 0 ≤ (-25 / 4 : ℝ) * a + (625 / 221 : ℝ) * m + (4375 / 884 : ℝ) := by first | assumption | linarith
                    have hq3 : 0 ≤ (25 / 4 : ℝ) * a + (-25 / 6 : ℝ) * b + (-17 / 4 : ℝ) := by first | assumption | linarith
                    exact tetra9 a b m hq0 hq1 hq2 hq3
                ·
                  have hq0 : 0 ≤ (25 / 3 : ℝ) * b + (-2 : ℝ) := by first | assumption | linarith
                  have hq1 : 0 ≤ (-475 / 461 : ℝ) * a + (-6950 / 1383 : ℝ) * b + (1250 / 461 : ℝ) * m + (917 / 461 : ℝ) := by first | assumption | linarith
                  have hq2 : 0 ≤ (-25 / 4 : ℝ) * a + (-25 / 6 : ℝ) * b + (29 / 4 : ℝ) := by first | assumption | linarith
                  have hq3 : 0 ≤ (13425 / 1844 : ℝ) * a + (2375 / 2766 : ℝ) * b + (-1250 / 461 : ℝ) * m + (-11505 / 1844 : ℝ) := by first | assumption | linarith
                  exact tetra5 a b m hq0 hq1 hq2 hq3
            ·
              by_cases hs69 : 0 ≤ (-25 / 4 : ℝ) * a + (-2375 / 3222 : ℝ) * b + (1250 / 537 : ℝ) * m + (3835 / 716 : ℝ)
              ·
                have hq0 : 0 ≤ (25 / 3 : ℝ) * b + (-2 : ℝ) := by first | assumption | linarith
                have hq1 : 0 ≤ (25 / 4 : ℝ) * a + (-25 / 6 : ℝ) * b + (-17 / 4 : ℝ) := by first | assumption | linarith
                have hq2 : 0 ≤ (-25 / 4 : ℝ) * a + (-2375 / 3222 : ℝ) * b + (1250 / 537 : ℝ) * m + (3835 / 716 : ℝ) := by first | assumption | linarith
                have hq3 : 0 ≤ (-5525 / 1611 : ℝ) * b + (-1250 / 537 : ℝ) * m + (339 / 179 : ℝ) := by first | assumption | linarith
                exact tetra4 a b m hq0 hq1 hq2 hq3
              ·
                have hq0 : 0 ≤ (25 / 3 : ℝ) * b + (-2 : ℝ) := by first | assumption | linarith
                have hq1 : 0 ≤ (-475 / 461 : ℝ) * a + (-6950 / 1383 : ℝ) * b + (1250 / 461 : ℝ) * m + (917 / 461 : ℝ) := by first | assumption | linarith
                have hq2 : 0 ≤ (-25 / 4 : ℝ) * a + (-25 / 6 : ℝ) * b + (29 / 4 : ℝ) := by first | assumption | linarith
                have hq3 : 0 ≤ (13425 / 1844 : ℝ) * a + (2375 / 2766 : ℝ) * b + (-1250 / 461 : ℝ) * m + (-11505 / 1844 : ℝ) := by first | assumption | linarith
                exact tetra5 a b m hq0 hq1 hq2 hq3
      ·
        by_cases hs72 : 0 ≤ (5525 / 922 : ℝ) * a + (-1250 / 461 : ℝ) * m + (-4375 / 922 : ℝ)
        ·
          have hq0 : 0 ≤ (-25 / 2 : ℝ) * a + (25 / 2 : ℝ) := by first | assumption | linarith
          have hq1 : 0 ≤ (25 / 4 : ℝ) * a + (25 / 6 : ℝ) * b + (-29 / 4 : ℝ) := by first | assumption | linarith
          have hq2 : 0 ≤ (475 / 1844 : ℝ) * a + (-25 / 6 : ℝ) * b + (1250 / 461 : ℝ) * m + (913 / 1844 : ℝ) := by first | assumption | linarith
          have hq3 : 0 ≤ (5525 / 922 : ℝ) * a + (-1250 / 461 : ℝ) * m + (-4375 / 922 : ℝ) := by first | assumption | linarith
          exact tetra2 a b m hq0 hq1 hq2 hq3
        ·
          have hq0 : 0 ≤ (-1250 / 221 : ℝ) * m + (575 / 221 : ℝ) := by first | assumption | linarith
          have hq1 : 0 ≤ (25 / 6 : ℝ) * b + (625 / 221 : ℝ) * m + (-1017 / 442 : ℝ) := by first | assumption | linarith
          have hq2 : 0 ≤ (-25 / 4 : ℝ) * a + (625 / 221 : ℝ) * m + (4375 / 884 : ℝ) := by first | assumption | linarith
          have hq3 : 0 ≤ (25 / 4 : ℝ) * a + (-25 / 6 : ℝ) * b + (-17 / 4 : ℝ) := by first | assumption | linarith
          exact tetra9 a b m hq0 hq1 hq2 hq3
    ·
      by_cases hs75 : 0 ≤ (25 / 4 : ℝ) * a + (25 / 6 : ℝ) * b + (-29 / 4 : ℝ)
      ·
        by_cases hs76 : 0 ≤ (475 / 1844 : ℝ) * a + (-25 / 6 : ℝ) * b + (1250 / 461 : ℝ) * m + (913 / 1844 : ℝ)
        ·
          by_cases hs77 : 0 ≤ (5525 / 922 : ℝ) * a + (-1250 / 461 : ℝ) * m + (-4375 / 922 : ℝ)
          ·
            have hq0 : 0 ≤ (-25 / 2 : ℝ) * a + (25 / 2 : ℝ) := by first | assumption | linarith
            have hq1 : 0 ≤ (25 / 4 : ℝ) * a + (25 / 6 : ℝ) * b + (-29 / 4 : ℝ) := by first | assumption | linarith
            have hq2 : 0 ≤ (475 / 1844 : ℝ) * a + (-25 / 6 : ℝ) * b + (1250 / 461 : ℝ) * m + (913 / 1844 : ℝ) := by first | assumption | linarith
            have hq3 : 0 ≤ (5525 / 922 : ℝ) * a + (-1250 / 461 : ℝ) * m + (-4375 / 922 : ℝ) := by first | assumption | linarith
            exact tetra2 a b m hq0 hq1 hq2 hq3
          ·
            have hq0 : 0 ≤ (-1250 / 221 : ℝ) * m + (575 / 221 : ℝ) := by first | assumption | linarith
            have hq1 : 0 ≤ (25 / 6 : ℝ) * b + (625 / 221 : ℝ) * m + (-1017 / 442 : ℝ) := by first | assumption | linarith
            have hq2 : 0 ≤ (-25 / 4 : ℝ) * a + (625 / 221 : ℝ) * m + (4375 / 884 : ℝ) := by first | assumption | linarith
            have hq3 : 0 ≤ (25 / 4 : ℝ) * a + (-25 / 6 : ℝ) * b + (-17 / 4 : ℝ) := by first | assumption | linarith
            exact tetra9 a b m hq0 hq1 hq2 hq3
        ·
          by_cases hs80 : 0 ≤ (4575 / 694 : ℝ) * a + (-475 / 347 : ℝ) * b + (1250 / 347 : ℝ) * m + (-4575 / 694 : ℝ)
          ·
            have hq0 : 0 ≤ (-25 / 2 : ℝ) * a + (25 / 2 : ℝ) := by first | assumption | linarith
            have hq1 : 0 ≤ (4575 / 694 : ℝ) * a + (-475 / 347 : ℝ) * b + (1250 / 347 : ℝ) * m + (-4575 / 694 : ℝ) := by first | assumption | linarith
            have hq2 : 0 ≤ (25 / 4 : ℝ) * a + (-25 / 6 : ℝ) * b + (-17 / 4 : ℝ) := by first | assumption | linarith
            have hq3 : 0 ≤ (-475 / 1388 : ℝ) * a + (11525 / 2082 : ℝ) * b + (-1250 / 347 : ℝ) * m + (-913 / 1388 : ℝ) := by first | assumption | linarith
            exact tetra3 a b m hq0 hq1 hq2 hq3
          ·
            have hq0 : 0 ≤ (-475 / 221 : ℝ) * a + (-475 / 221 : ℝ) * b + (1250 / 221 : ℝ) * m + (475 / 221 : ℝ) := by first | assumption | linarith
            have hq1 : 0 ≤ (-4575 / 884 : ℝ) * a + (475 / 442 : ℝ) * b + (-625 / 221 : ℝ) * m + (4575 / 884 : ℝ) := by first | assumption | linarith
            have hq2 : 0 ≤ (25 / 4 : ℝ) * a + (25 / 6 : ℝ) * b + (-29 / 4 : ℝ) := by first | assumption | linarith
            have hq3 : 0 ≤ (475 / 442 : ℝ) * a + (-2050 / 663 : ℝ) * b + (-625 / 221 : ℝ) * m + (409 / 442 : ℝ) := by first | assumption | linarith
            exact tetra10 a b m hq0 hq1 hq2 hq3
      ·
        by_cases hs83 : 0 ≤ (4575 / 694 : ℝ) * a + (-475 / 347 : ℝ) * b + (1250 / 347 : ℝ) * m + (-4575 / 694 : ℝ)
        ·
          have hq0 : 0 ≤ (25 / 3 : ℝ) * b + (-2 : ℝ) := by first | assumption | linarith
          have hq1 : 0 ≤ (-475 / 461 : ℝ) * a + (-6950 / 1383 : ℝ) * b + (1250 / 461 : ℝ) * m + (917 / 461 : ℝ) := by first | assumption | linarith
          have hq2 : 0 ≤ (-25 / 4 : ℝ) * a + (-25 / 6 : ℝ) * b + (29 / 4 : ℝ) := by first | assumption | linarith
          have hq3 : 0 ≤ (13425 / 1844 : ℝ) * a + (2375 / 2766 : ℝ) * b + (-1250 / 461 : ℝ) * m + (-11505 / 1844 : ℝ) := by first | assumption | linarith
          exact tetra5 a b m hq0 hq1 hq2 hq3
        ·
          by_cases hs85 : 0 ≤ (-25 / 4 : ℝ) * a + (-2375 / 3222 : ℝ) * b + (1250 / 537 : ℝ) * m + (3835 / 716 : ℝ)
          ·
            have hq0 : 0 ≤ (25 / 3 : ℝ) * b + (-2 : ℝ) := by first | assumption | linarith
            have hq1 : 0 ≤ (25 / 4 : ℝ) * a + (-25 / 6 : ℝ) * b + (-17 / 4 : ℝ) := by first | assumption | linarith
            have hq2 : 0 ≤ (-25 / 4 : ℝ) * a + (-2375 / 3222 : ℝ) * b + (1250 / 537 : ℝ) * m + (3835 / 716 : ℝ) := by first | assumption | linarith
            have hq3 : 0 ≤ (-5525 / 1611 : ℝ) * b + (-1250 / 537 : ℝ) * m + (339 / 179 : ℝ) := by first | assumption | linarith
            exact tetra4 a b m hq0 hq1 hq2 hq3
          ·
            by_cases hs87 : 0 ≤ (-475 / 461 : ℝ) * a + (-6950 / 1383 : ℝ) * b + (1250 / 461 : ℝ) * m + (917 / 461 : ℝ)
            ·
              have hq0 : 0 ≤ (25 / 3 : ℝ) * b + (-2 : ℝ) := by first | assumption | linarith
              have hq1 : 0 ≤ (-475 / 461 : ℝ) * a + (-6950 / 1383 : ℝ) * b + (1250 / 461 : ℝ) * m + (917 / 461 : ℝ) := by first | assumption | linarith
              have hq2 : 0 ≤ (-25 / 4 : ℝ) * a + (-25 / 6 : ℝ) * b + (29 / 4 : ℝ) := by first | assumption | linarith
              have hq3 : 0 ≤ (13425 / 1844 : ℝ) * a + (2375 / 2766 : ℝ) * b + (-1250 / 461 : ℝ) * m + (-11505 / 1844 : ℝ) := by first | assumption | linarith
              exact tetra5 a b m hq0 hq1 hq2 hq3
            ·
              have hq0 : 0 ≤ (-475 / 221 : ℝ) * a + (-475 / 221 : ℝ) * b + (1250 / 221 : ℝ) * m + (475 / 221 : ℝ) := by first | assumption | linarith
              have hq1 : 0 ≤ (475 / 442 : ℝ) * a + (3475 / 663 : ℝ) * b + (-625 / 221 : ℝ) * m + (-917 / 442 : ℝ) := by first | assumption | linarith
              have hq2 : 0 ≤ (6475 / 884 : ℝ) * a + (475 / 442 : ℝ) * b + (-625 / 221 : ℝ) * m + (-5591 / 884 : ℝ) := by first | assumption | linarith
              have hq3 : 0 ≤ (-25 / 4 : ℝ) * a + (-25 / 6 : ℝ) * b + (29 / 4 : ℝ) := by first | assumption | linarith
              exact tetra11 a b m hq0 hq1 hq2 hq3
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainGeometryFinal.LowCell5
