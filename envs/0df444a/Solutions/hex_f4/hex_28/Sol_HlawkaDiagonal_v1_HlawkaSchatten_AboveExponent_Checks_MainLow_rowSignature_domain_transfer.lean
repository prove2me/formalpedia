-- Prove2me | solution 1 for HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLow.rowSignature_domain_transfer
-- status  : ACCEPTED   (prove)
-- author  : @savarin
-- created : 2026-12-18T00:12:51.919145+00:00
-- url     : https://prove2.me/submissions/5634bbb4-5032-47cc-8009-0b1bbd6e5ba1

import Definitions.hex_45.hex_64.Def_HlawkaDiagonal_v1_Data_FinalSupport_AboveExponent_Checks_MainLowContract
import Definitions.hex_a0.hex_54.Def_HlawkaDiagonal_v1_Data_FinalSupport_AboveExponent_Checks_MainLowShape
import Definitions.hex_95.hex_a9.Def_HlawkaDiagonal_v1_Data_FinalSupport_AboveExponent_Checks_Support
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
namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.Support
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.Support
set_option autoImplicit false
open scoped BigOperators Topology ContDiff

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLow
open HlawkaSchatten.AboveExponent.Checks.Support
/-- Every original column, including its entire ordered branch list, is preserved. -/
private theorem rowSignature_column_eq (R : Row) (i : ℕ) :
    (rowSignature R).column i = (R.column i).branches.map branchSignature := by
  change (R.columns.map (fun c => c.branches.map branchSignature)).getD i
    ((default : Column).branches.map branchSignature) = _
  rw [List.getD_map]
  rfl
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLow

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLow
open HlawkaSchatten.AboveExponent.Checks.Support
/-- Every selected original branch is preserved at the same index. -/
private theorem rowSignature_branch_eq (R : Row) (i b : ℕ) :
    (rowSignature R).branch i b = branchSignature ((R.column i).branch b) := by
  unfold RowSignature.branch
  rw [rowSignature_column_eq, List.getD_map]
  rfl
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLow

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLow
open HlawkaSchatten.AboveExponent.Checks.Support
/-- Every original requested field is preserved at the same index. -/
private theorem rowSignature_request_eq (R : Row) (i b j : ℕ) :
    (rowSignature R).request i b j = requestSignature (((R.column i).branch b).request j) := by
  unfold RowSignature.request
  rw [rowSignature_branch_eq]
  change (((R.column i).branch b).requests.map requestSignature).getD j
    (requestSignature default) = _
  rw [List.getD_map]
  rfl
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLow

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLow
open HlawkaSchatten.AboveExponent.Checks.Support
/-- The exact original column count is preserved. -/
private theorem rowSignature_column_count (R : Row) : (rowSignature R).columns.length = R.columns.length := by
  simp only [rowSignature, List.length_map]
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLow

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLow
open HlawkaSchatten.AboveExponent.Checks.Support
/-- The exact original request count is preserved, including the exact H=1 empty branch. -/
private theorem rowSignature_request_count (R : Row) (i b : ℕ) :
    ((rowSignature R).branch i b).requests.length = ((R.column i).branch b).requests.length := by
  rw [rowSignature_branch_eq]
  simp only [branchSignature, List.length_map]
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLow

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLow
open HlawkaSchatten.AboveExponent.Checks.Support
/-- Every requested signature interval is exactly the original requested interval. -/
theorem _root_.solution (R : Row) (choose : ℕ → ℕ) (y : ℕ → ℕ → ℝ)
    (h : (rowSignature R).Domains choose y) :
    ∀ i, i < R.columns.length → ∀ j,
      j < ((R.column i).branch (choose i)).requests.length →
      ((((R.column i).branch (choose i)).request j).lo : ℝ) ≤ y i j ∧
        y i j ≤ ((((R.column i).branch (choose i)).request j).hi : ℝ) := by
  intro i hi j hj
  have his : i < (rowSignature R).columns.length := by rwa [rowSignature_column_count]
  have hjs : j < ((rowSignature R).branch i (choose i)).requests.length := by
    rwa [rowSignature_request_count]
  have hh := h i his j hjs
  rw [rowSignature_request_eq] at hh
  simpa only [requestSignature] using hh
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLow
