-- Prove2me | solution 1 for HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainGeometryFinal.LowCell9.tetra19
-- status  : ACCEPTED   (prove)
-- author  : @savarin
-- created : 2026-12-18T03:17:43.972987+00:00
-- url     : https://prove2.me/submissions/f1164fe9-15f1-455f-8139-07cd61375070

import Definitions.hex_0f.hex_e1.Def_HlawkaDiagonal_v1_Data_FinalSupport_AboveExponent_Checks_MainGeometryFinal_LowCell9DataSplitV1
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

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainGeometryFinal.LowCell9

set_option maxHeartbeats 0 in
theorem _root_.solution (a b m : ℝ)
    (hq0 : 0 ≤ (-95000 / 62069 : ℝ) * a + (-95000 / 62069 : ℝ) * b + (250000 / 62069 : ℝ) * m + (95000 / 62069 : ℝ))
    (hq1 : 0 ≤ (313750 / 79803 : ℝ) * a + (313750 / 79803 : ℝ) * b + (49375 / 79803 : ℝ) * m + (-313750 / 79803 : ℝ))
    (hq2 : 0 ≤ (690175 / 372414 : ℝ) * a + (-1982500 / 186207 : ℝ) * b + (-908125 / 186207 : ℝ) * m + (427067 / 372414 : ℝ))
    (hq3 : 0 ≤ (-4753025 / 1117242 : ℝ) * a + (4606250 / 558621 : ℝ) * b + (128750 / 558621 : ℝ) * m + (2518541 / 1117242 : ℝ))
    : ∃ w : Fin 12 → ℝ, (∀ i, 0 ≤ w i) ∧ (∑ i, w i) = 1 ∧
      (∑ i, w i * vertices i 0) = a ∧ (∑ i, w i * vertices i 1) = b ∧
      (∑ i, w i * vertices i 2) = m := by
  simp only [vertices]
  refine ⟨![(-23750 / 186207 : ℝ) * a + (-23750 / 186207 : ℝ) * b + (62500 / 186207 : ℝ) * m + (23750 / 186207 : ℝ), (-23750 / 186207 : ℝ) * a + (-23750 / 186207 : ℝ) * b + (62500 / 186207 : ℝ) * m + (23750 / 186207 : ℝ), (-23750 / 186207 : ℝ) * a + (-23750 / 186207 : ℝ) * b + (62500 / 186207 : ℝ) * m + (23750 / 186207 : ℝ), (-23750 / 186207 : ℝ) * a + (-23750 / 186207 : ℝ) * b + (62500 / 186207 : ℝ) * m + (23750 / 186207 : ℝ), (-4895525 / 1117242 : ℝ) * a + (4535000 / 558621 : ℝ) * b + (316250 / 558621 : ℝ) * m + (2661041 / 1117242 : ℝ), (-23750 / 186207 : ℝ) * a + (-23750 / 186207 : ℝ) * b + (62500 / 186207 : ℝ) * m + (23750 / 186207 : ℝ), (214225 / 124138 : ℝ) * a + (-668750 / 62069 : ℝ) * b + (-281875 / 62069 : ℝ) * m + (158189 / 124138 : ℝ), (-23750 / 186207 : ℝ) * a + (-23750 / 186207 : ℝ) * b + (62500 / 186207 : ℝ) * m + (23750 / 186207 : ℝ), (-23750 / 186207 : ℝ) * a + (-23750 / 186207 : ℝ) * b + (62500 / 186207 : ℝ) * m + (23750 / 186207 : ℝ), (-23750 / 186207 : ℝ) * a + (-23750 / 186207 : ℝ) * b + (62500 / 186207 : ℝ) * m + (23750 / 186207 : ℝ), (2125000 / 558621 : ℝ) * a + (2125000 / 558621 : ℝ) * b + (533125 / 558621 : ℝ) * m + (-2125000 / 558621 : ℝ), (-23750 / 186207 : ℝ) * a + (-23750 / 186207 : ℝ) * b + (62500 / 186207 : ℝ) * m + (23750 / 186207 : ℝ)], ?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i <;> simp only [Matrix.cons_val_zero', Matrix.cons_val_succ', Matrix.cons_val_fin_one] <;> linarith only [hq0, hq1, hq2, hq3]
  · norm_num [Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four, Matrix.head_cons, Matrix.tail_cons, Fin.sum_univ_succ, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] <;> ring
  · norm_num [Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four, Matrix.head_cons, Matrix.tail_cons, Fin.sum_univ_succ, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] <;> ring
  · norm_num [Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four, Matrix.head_cons, Matrix.tail_cons, Fin.sum_univ_succ, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] <;> ring
  · norm_num [Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four, Matrix.head_cons, Matrix.tail_cons, Fin.sum_univ_succ, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] <;> ring
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainGeometryFinal.LowCell9
