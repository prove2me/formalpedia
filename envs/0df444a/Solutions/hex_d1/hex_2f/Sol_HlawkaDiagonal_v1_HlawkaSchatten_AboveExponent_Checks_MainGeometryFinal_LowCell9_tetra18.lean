-- Prove2me | solution 1 for HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainGeometryFinal.LowCell9.tetra18
-- status  : ACCEPTED   (prove)
-- author  : @savarin
-- created : 2026-12-18T03:17:42.807101+00:00
-- url     : https://prove2.me/submissions/ce617655-0854-4c4a-822e-1497736c4bcb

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
    (hq1 : 0 ≤ (12908125 / 6641383 : ℝ) * a + (51701250 / 6641383 : ℝ) * b + (4824375 / 6641383 : ℝ) * m + (-19115025 / 6641383 : ℝ))
    (hq2 : 0 ≤ (109319575 / 26565532 : ℝ) * a + (-52971875 / 6641383 : ℝ) * b + (-1480625 / 6641383 : ℝ) * m + (-57926443 / 26565532 : ℝ))
    (hq3 : 0 ≤ (-1124225 / 248276 : ℝ) * a + (106875 / 62069 : ℝ) * b + (-281250 / 62069 : ℝ) * m + (1124225 / 248276 : ℝ))
    : ∃ w : Fin 12 → ℝ, (∀ i, 0 ≤ w i) ∧ (∑ i, w i) = 1 ∧
      (∑ i, w i * vertices i 0) = a ∧ (∑ i, w i * vertices i 1) = b ∧
      (∑ i, w i * vertices i 2) = m := by
  simp only [vertices]
  refine ⟨![(-23750 / 186207 : ℝ) * a + (-23750 / 186207 : ℝ) * b + (62500 / 186207 : ℝ) * m + (23750 / 186207 : ℝ), (-23750 / 186207 : ℝ) * a + (-23750 / 186207 : ℝ) * b + (62500 / 186207 : ℝ) * m + (23750 / 186207 : ℝ), (-23750 / 186207 : ℝ) * a + (-23750 / 186207 : ℝ) * b + (62500 / 186207 : ℝ) * m + (23750 / 186207 : ℝ), (-23750 / 186207 : ℝ) * a + (-23750 / 186207 : ℝ) * b + (62500 / 186207 : ℝ) * m + (23750 / 186207 : ℝ), (-23750 / 186207 : ℝ) * a + (-23750 / 186207 : ℝ) * b + (62500 / 186207 : ℝ) * m + (23750 / 186207 : ℝ), (-23750 / 186207 : ℝ) * a + (-23750 / 186207 : ℝ) * b + (62500 / 186207 : ℝ) * m + (23750 / 186207 : ℝ), (-3467675 / 744828 : ℝ) * a + (296875 / 186207 : ℝ) * b + (-781250 / 186207 : ℝ) * m + (3467675 / 744828 : ℝ), (-23750 / 186207 : ℝ) * a + (-23750 / 186207 : ℝ) * b + (62500 / 186207 : ℝ) * m + (23750 / 186207 : ℝ), (317793725 / 79696596 : ℝ) * a + (-161456875 / 19924149 : ℝ) * b + (2245625 / 19924149 : ℝ) * m + (-163614329 / 79696596 : ℝ), (-23750 / 186207 : ℝ) * a + (-23750 / 186207 : ℝ) * b + (62500 / 186207 : ℝ) * m + (23750 / 186207 : ℝ), (36183125 / 19924149 : ℝ) * a + (152562500 / 19924149 : ℝ) * b + (21160625 / 19924149 : ℝ) * m + (-54803825 / 19924149 : ℝ), (-23750 / 186207 : ℝ) * a + (-23750 / 186207 : ℝ) * b + (62500 / 186207 : ℝ) * m + (23750 / 186207 : ℝ)], ?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i <;> simp only [Matrix.cons_val_zero', Matrix.cons_val_succ', Matrix.cons_val_fin_one] <;> linarith only [hq0, hq1, hq2, hq3]
  · norm_num [Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four, Matrix.head_cons, Matrix.tail_cons, Fin.sum_univ_succ, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] <;> ring
  · norm_num [Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four, Matrix.head_cons, Matrix.tail_cons, Fin.sum_univ_succ, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] <;> ring
  · norm_num [Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four, Matrix.head_cons, Matrix.tail_cons, Fin.sum_univ_succ, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] <;> ring
  · norm_num [Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four, Matrix.head_cons, Matrix.tail_cons, Fin.sum_univ_succ, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] <;> ring
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainGeometryFinal.LowCell9
