-- Prove2me | solution 1 for HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.three_norms_ordered_permutation
-- status  : ACCEPTED   (prove)
-- author  : @savarin
-- created : 2026-12-18T04:35:51.128065+00:00
-- url     : https://prove2.me/submissions/b754dbfc-5b25-44e3-ad2b-bea6c164cd24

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
namespace HlawkaDiagonal_v1.HlawkaSchatten
end HlawkaDiagonal_v1.HlawkaSchatten
namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Geometry
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Geometry
namespace HlawkaDiagonal_v1.HlawkaSchatten.DiagonalConstruction
end HlawkaDiagonal_v1.HlawkaSchatten.DiagonalConstruction
set_option autoImplicit false
open scoped BigOperators Topology ContDiff

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction Geometry
/-- The literal three-entry order is selected by one actual simultaneous permutation. -/
theorem _root_.solution (n : Fin 3 → ℝ) :
    ∃ e : Equiv.Perm (Fin 3),n (e 2) ≤ n (e 1) ∧ n (e 1) ≤ n (e 0) := by
  have hfin3_01 : (0 : Fin 3) ≠ 1 := by decide
  have hfin3_02 : (0 : Fin 3) ≠ 2 := by decide
  have hfin3_10 : (1 : Fin 3) ≠ 0 := by decide
  have hfin3_12 : (1 : Fin 3) ≠ 2 := by decide
  have hfin3_20 : (2 : Fin 3) ≠ 0 := by decide
  have hfin3_21 : (2 : Fin 3) ≠ 1 := by decide
  by_cases h01 : n 1 ≤ n 0
  · by_cases h12 : n 2 ≤ n 1
    · exact ⟨Equiv.refl _,h12,h01⟩
    · by_cases h02 : n 2 ≤ n 0
      · refine ⟨Equiv.swap 1 2,?_,?_⟩
        · simpa only [Equiv.swap_apply_right,Equiv.swap_apply_left] using (le_of_not_ge h12)
        · simpa [hfin3_01, hfin3_02, hfin3_10, hfin3_12, hfin3_20, hfin3_21, Equiv.swap_apply_def] using h02
      · refine ⟨(Equiv.swap (0:Fin 3) 2).trans (Equiv.swap 0 1),?_,?_⟩
        all_goals norm_num [hfin3_01, hfin3_02, hfin3_10, hfin3_12, hfin3_20, hfin3_21, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four, Matrix.head_cons, Matrix.tail_cons, Equiv.trans_apply,Equiv.swap_apply_def] <;> linarith only [h01,h02]
  · by_cases h02 : n 2 ≤ n 0
    · refine ⟨Equiv.swap 0 1,?_,?_⟩
      · simpa [hfin3_01, hfin3_02, hfin3_10, hfin3_12, hfin3_20, hfin3_21, Equiv.swap_apply_def] using h02
      · simpa only [Equiv.swap_apply_left,Equiv.swap_apply_right] using (le_of_not_ge h01)
    · by_cases h12 : n 2 ≤ n 1
      · refine ⟨(Equiv.swap (0:Fin 3) 1).trans (Equiv.swap 0 2),?_,?_⟩
        all_goals norm_num [hfin3_01, hfin3_02, hfin3_10, hfin3_12, hfin3_20, hfin3_21, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four, Matrix.head_cons, Matrix.tail_cons, Equiv.trans_apply,Equiv.swap_apply_def] <;> linarith only [h02,h12]
      · refine ⟨Equiv.swap 0 2,?_,?_⟩
        · simpa [hfin3_01, hfin3_02, hfin3_10, hfin3_12, hfin3_20, hfin3_21, Equiv.swap_apply_def] using (le_of_not_ge h01)
        · simpa [hfin3_01, hfin3_02, hfin3_10, hfin3_12, hfin3_20, hfin3_21, Equiv.swap_apply_def] using (le_of_not_ge h12)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent
