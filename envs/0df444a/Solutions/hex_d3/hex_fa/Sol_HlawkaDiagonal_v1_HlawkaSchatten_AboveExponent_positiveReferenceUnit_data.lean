-- Prove2me | solution 1 for HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.positiveReferenceUnit_data
-- status  : ACCEPTED   (prove)
-- author  : @savarin
-- created : 2026-12-17T22:13:18.798905+00:00
-- url     : https://prove2.me/submissions/b0178bac-a938-4f52-bbd3-ec0a7d334a0a

import Definitions.hex_a3.hex_a7.Def_HlawkaDiagonal_v1_Data_AboveExponent_Checks_SourceTemplateDefinitions
import Definitions.hex_c4.hex_ec.Def_HlawkaDiagonal_v1_Data_AboveExponent_Comparison_ReferenceUnit
import Definitions.hex_da.hex_a2.Def_HlawkaSchatten_DiagonalConstruction_NormHessian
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
namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent
namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.SourceTemplate
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.SourceTemplate
namespace HlawkaDiagonal_v1.HlawkaSchatten.DiagonalConstruction
end HlawkaDiagonal_v1.HlawkaSchatten.DiagonalConstruction
set_option autoImplicit false
open scoped BigOperators Topology ContDiff


namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction Checks.SourceTemplate
theorem _root_.solution {p tau : ℝ} (hp : 0 < p) (ht0 : 0 < tau) (ht1 : tau ≤ 1)
    (i : Fin 3) :
    (∀ m, 0 < positiveReferenceUnit p tau i m) ∧
      _root_.HlawkaSchatten.DiagonalConstruction.powerSum p (positiveReferenceUnit p tau i) = 1 ∧
      (∀ m, (normalizedModel p tau 0).d ≤ positiveReferenceUnit p tau i m) ∧
      (∀ m, (normalizedModel p tau 0).d^p ≤ (positiveReferenceUnit p tau i m)^p) := by
  let u := (2+tau^p)^(-1/p)
  let d := tau*u
  have hb : 0 < 2+tau^p := by positivity
  have hu : 0 < u := Real.rpow_pos_of_pos hb _
  have hd : 0 < d := mul_pos ht0 hu
  have hdu : d ≤ u := by
    dsimp only [d]
    simpa only [one_mul] using mul_le_mul_of_nonneg_right ht1 hu.le
  have hup : u^p = 1/(2+tau^p) := by
    dsimp only [u]
    rw [← Real.rpow_mul hb.le, show (-1/p)*p = (-1 : ℝ) by field_simp [hp.ne'],
      Real.rpow_neg_one, one_div]
  have hsum : d^p+u^p+u^p = 1 := by
    rw [show d = tau*u by rfl, Real.mul_rpow ht0.le hu.le, hup]
    field_simp [hb.ne']
    <;> ring
  have hpos (m : Fin 3) : 0 < positiveReferenceUnit p tau i m := by
    change 0 < if m=i then d else u
    split_ifs <;> assumption
  have hmin (m : Fin 3) : (normalizedModel p tau 0).d ≤ positiveReferenceUnit p tau i m := by
    change d ≤ if m=i then d else u
    split_ifs
    · exact le_rfl
    · exact hdu
  have h01 : (0 : Fin 3) ≠ 1 := by decide
  have h02 : (0 : Fin 3) ≠ 2 := by decide
  have h10 : (1 : Fin 3) ≠ 0 := by decide
  have h12 : (1 : Fin 3) ≠ 2 := by decide
  have h20 : (2 : Fin 3) ≠ 0 := by decide
  have h21 : (2 : Fin 3) ≠ 1 := by decide
  refine ⟨hpos, ?_, hmin, ?_⟩
  · change (∑ m : Fin 3, |if m=i then d else u|^p) = 1
    fin_cases i <;>
      norm_num [Fin.sum_univ_three, h01, h02, h10, h12, h20, h21, abs_of_pos hd, abs_of_pos hu] <;>
      (try rw [if_pos (show (2 : Fin 3) = ⟨2, by decide⟩ from rfl)]) <;>
      norm_num [abs_of_pos hd, abs_of_pos hu] <;> nlinarith only [hsum]
  · intro m
    exact Real.rpow_le_rpow hd.le (hmin m) hp.le
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent
