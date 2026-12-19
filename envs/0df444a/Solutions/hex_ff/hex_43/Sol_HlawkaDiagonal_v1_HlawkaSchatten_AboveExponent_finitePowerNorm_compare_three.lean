-- Prove2me | solution 1 for HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.finitePowerNorm_compare_three
-- status  : ACCEPTED   (prove)
-- author  : @savarin
-- created : 2026-12-17T21:55:51.602973+00:00
-- url     : https://prove2.me/submissions/2f23f3cc-ccbb-4ccd-a1d0-8c297d998c88

import Definitions.hex_f1.hex_24.Def_HlawkaSchatten_DiagonalConstruction_Basic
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
/-- The dimension-three norm comparison includes equality and every zero coordinate. -/
theorem _root_.solution {u p : ℝ} (hu : 0 < u) (hup : u ≤ p)
    (x : Fin 3 → ℝ) :
    _root_.HlawkaSchatten.DiagonalConstruction.lpNorm u x ≤ Real.exp (Real.log 3 * (1 / u - 1 / p)) * _root_.HlawkaSchatten.DiagonalConstruction.lpNorm p x := by
  classical
  have hp : 0 < p := hu.trans_le hup
  let Q : ℝ := ∑ i, ‖x i‖ ^ u
  let R : ℝ := ∑ i, ‖x i‖ ^ p
  have hQ : 0 ≤ Q := Finset.sum_nonneg (fun i _ => Real.rpow_nonneg (norm_nonneg _) _)
  have hR : 0 ≤ R := Finset.sum_nonneg (fun i _ => Real.rpow_nonneg (norm_nonneg _) _)
  have hpow (i : Fin 3) : (‖x i‖ ^ u) ^ (p / u) = ‖x i‖ ^ p := by
    rw [← Real.rpow_mul (norm_nonneg _)]
    congr 1
    field_simp [hu.ne']
  have hm := Real.rpow_sum_le_const_mul_sum_rpow_of_nonneg
    (s := Finset.univ) (f := fun i : Fin 3 => ‖x i‖ ^ u)
    ((one_le_div hu).mpr hup) (fun i _ => Real.rpow_nonneg (norm_nonneg _) _)
  simp_rw [hpow] at hm
  norm_num only [Finset.card_univ, Fintype.card_fin, Nat.cast_ofNat] at hm
  change Q ^ (p / u) ≤ (3 : ℝ) ^ (p / u - 1) * R at hm
  have hr := Real.rpow_le_rpow (Real.rpow_nonneg hQ (p / u)) hm
    (one_div_nonneg.mpr hp.le)
  rw [← Real.rpow_mul hQ,
    Real.mul_rpow (Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 3) _) hR,
    ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 3)] at hr
  have heL : (p / u) * (1 / p) = 1 / u := by field_simp [hu.ne', hp.ne']
  have heR : (p / u - 1) * (1 / p) = 1 / u - 1 / p := by
    field_simp [hu.ne', hp.ne']
    <;> ring
  rw [heL, heR, Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 3)] at hr
  exact hr
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent
