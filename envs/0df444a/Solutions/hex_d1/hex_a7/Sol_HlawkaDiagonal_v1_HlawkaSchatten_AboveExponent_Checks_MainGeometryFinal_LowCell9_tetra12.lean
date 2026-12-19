-- Prove2me | solution 1 for HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainGeometryFinal.LowCell9.tetra12
-- status  : ACCEPTED   (prove)
-- author  : @savarin
-- created : 2026-12-18T03:15:05.714038+00:00
-- url     : https://prove2.me/submissions/8286cfcd-b4bd-4d62-bb58-9f50c269a1c1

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
    (hq0 : 0 ≤ (5000 / 987 : ℝ) * a + (5000 / 987 : ℝ) * b + (5000 / 987 : ℝ) * m + (-5000 / 987 : ℝ))
    (hq1 : 0 ≤ (-6275 / 846 : ℝ) * a + (-6275 / 846 : ℝ) * b + (-1975 / 1692 : ℝ) * m + (6275 / 846 : ℝ))
    (hq2 : 0 ≤ (-36325 / 5922 : ℝ) * a + (-55175 / 2961 : ℝ) * b + (-36325 / 5922 : ℝ) * m + (54091 / 5922 : ℝ))
    (hq3 : 0 ≤ (8375 / 987 : ℝ) * a + (41425 / 1974 : ℝ) * b + (8825 / 3948 : ℝ) * m + (-10349 / 987 : ℝ))
    : ∃ w : Fin 12 → ℝ, (∀ i, 0 ≤ w i) ∧ (∑ i, w i) = 1 ∧
      (∑ i, w i * vertices i 0) = a ∧ (∑ i, w i * vertices i 1) = b ∧
      (∑ i, w i * vertices i 2) = m := by
  simp only [vertices]
  refine ⟨![(1250 / 2961 : ℝ) * a + (1250 / 2961 : ℝ) * b + (1250 / 2961 : ℝ) * m + (-1250 / 2961 : ℝ), (1250 / 2961 : ℝ) * a + (1250 / 2961 : ℝ) * b + (1250 / 2961 : ℝ) * m + (-1250 / 2961 : ℝ), (-41425 / 5922 : ℝ) * a + (-41425 / 5922 : ℝ) * b + (-8825 / 11844 : ℝ) * m + (41425 / 5922 : ℝ), (1250 / 2961 : ℝ) * a + (1250 / 2961 : ℝ) * b + (1250 / 2961 : ℝ) * m + (-1250 / 2961 : ℝ), (26375 / 2961 : ℝ) * a + (126775 / 5922 : ℝ) * b + (31475 / 11844 : ℝ) * m + (-32297 / 2961 : ℝ), (1250 / 2961 : ℝ) * a + (1250 / 2961 : ℝ) * b + (1250 / 2961 : ℝ) * m + (-1250 / 2961 : ℝ), (-11275 / 1974 : ℝ) * a + (-17975 / 987 : ℝ) * b + (-11275 / 1974 : ℝ) * m + (17197 / 1974 : ℝ), (1250 / 2961 : ℝ) * a + (1250 / 2961 : ℝ) * b + (1250 / 2961 : ℝ) * m + (-1250 / 2961 : ℝ), (1250 / 2961 : ℝ) * a + (1250 / 2961 : ℝ) * b + (1250 / 2961 : ℝ) * m + (-1250 / 2961 : ℝ), (1250 / 2961 : ℝ) * a + (1250 / 2961 : ℝ) * b + (1250 / 2961 : ℝ) * m + (-1250 / 2961 : ℝ), (1250 / 2961 : ℝ) * a + (1250 / 2961 : ℝ) * b + (1250 / 2961 : ℝ) * m + (-1250 / 2961 : ℝ), (1250 / 2961 : ℝ) * a + (1250 / 2961 : ℝ) * b + (1250 / 2961 : ℝ) * m + (-1250 / 2961 : ℝ)], ?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i <;> simp only [Matrix.cons_val_zero', Matrix.cons_val_succ', Matrix.cons_val_fin_one] <;> linarith only [hq0, hq1, hq2, hq3]
  · norm_num [Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four, Matrix.head_cons, Matrix.tail_cons, Fin.sum_univ_succ, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] <;> ring
  · norm_num [Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four, Matrix.head_cons, Matrix.tail_cons, Fin.sum_univ_succ, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] <;> ring
  · norm_num [Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four, Matrix.head_cons, Matrix.tail_cons, Fin.sum_univ_succ, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] <;> ring
  · norm_num [Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four, Matrix.head_cons, Matrix.tail_cons, Fin.sum_univ_succ, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] <;> ring
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainGeometryFinal.LowCell9
