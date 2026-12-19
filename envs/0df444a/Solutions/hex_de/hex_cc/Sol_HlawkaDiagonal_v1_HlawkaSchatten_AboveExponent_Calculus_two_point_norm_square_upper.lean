-- Prove2me | solution 1 for HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Calculus.two_point_norm_square_upper
-- status  : ACCEPTED   (prove)
-- author  : @savarin
-- created : 2026-12-18T00:12:41.724487+00:00
-- url     : https://prove2.me/submissions/0ef2204f-8e73-4aa1-a3cc-ad07673012b0

import Definitions.hex_f1.hex_24.Def_HlawkaSchatten_DiagonalConstruction_Basic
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
import Theorems.hex_ce.hex_c4.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_Calculus_norm_square_line_upper
import Theorems.hex_35.hex_23.Thm_HlawkaDiagonal_v1_HlawkaSchatten_DiagonalConstruction_lpNorm_const
namespace HlawkaDiagonal_v1.HlawkaSchatten.DiagonalConstruction
end HlawkaDiagonal_v1.HlawkaSchatten.DiagonalConstruction
set_option autoImplicit false
open scoped BigOperators Topology ContDiff

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Calculus
open HlawkaSchatten.DiagonalConstruction
/-- The original normalized two-point norm square is bounded across all coordinate-axis crossings. -/
theorem _root_.solution {p c y : ℝ} (hp : 2 < p) (hc : 0 < c) (hy : 0 ≤ y) :
    _root_.HlawkaSchatten.DiagonalConstruction.lpNorm p (![c + y, c - y] : Fin 2 → ℝ) ^ 2 / ((2 : ℝ) ^ (1 / p)) ^ 2 ≤
      c ^ 2 + (p - 1) * y ^ 2 := by
  let v : Fin 2 → ℝ := ![c, c]
  let h : Fin 2 → ℝ := ![1, -1]
  have hp0 : 0 < p := by linarith only [hp]
  have hpath (t : ℝ) : v + t • h ≠ 0 := by
    intro hh
    have h0 := congrFun hh 0
    have h1 := congrFun hh 1
    change c + t * 1 = 0 at h0
    change c + t * (-1) = 0 at h1
    nlinarith only [h0, h1, hc]
  have hvec : v + y • h = (![c + y, c - y] : Fin 2 → ℝ) := by
    ext i
    fin_cases i <;> simp [v, h, Pi.add_apply, Pi.smul_apply, smul_eq_mul] <;> ring
  have hvconst : v = fun _ : Fin 2 => c := by ext i; fin_cases i <;> rfl
  have hvnorm : _root_.HlawkaSchatten.DiagonalConstruction.lpNorm p v = (2 : ℝ) ^ (1 / p) * c := by
    rw [hvconst, lpNorm_const hp0]
    simp only [Fintype.card_fin, Nat.cast_ofNat, Real.norm_eq_abs, abs_of_pos hc]
  have hhnorm : _root_.HlawkaSchatten.DiagonalConstruction.lpNorm p h = (2 : ℝ) ^ (1 / p) := by
    norm_num [_root_.HlawkaSchatten.DiagonalConstruction.lpNorm, h, Fin.sum_univ_two]
  have hpair : _root_.HlawkaSchatten.DiagonalConstruction.powerPair p v h = 0 := by
    simp [_root_.HlawkaSchatten.DiagonalConstruction.powerPair, v, h, Fin.sum_univ_two]
  have hslope : _root_.HlawkaSchatten.DiagonalConstruction.normSlope p v h = 0 := by rw [_root_.HlawkaSchatten.DiagonalConstruction.normSlope, hpair, mul_zero]
  have hbound := norm_square_line_upper hp v h hy hpath
  rw [hvec, hvnorm, hhnorm, hslope] at hbound
  have hden : 0 < ((2 : ℝ) ^ (1 / p)) ^ 2 := sq_pos_of_pos (Real.rpow_pos_of_pos (by norm_num) _)
  apply (div_le_iff₀ hden).mpr
  nlinarith only [hbound]
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Calculus
