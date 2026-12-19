-- Prove2me | solution 1 for HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Calculus.norm_square_curvature_le
-- status  : ACCEPTED   (prove)
-- author  : @savarin
-- created : 2026-12-17T22:38:46.424648+00:00
-- url     : https://prove2.me/submissions/fe228c08-a618-4a5b-bd98-35c1340c7527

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
import Theorems.hex_d8.hex_c0.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_Calculus_powerQuad_le_holder
import Theorems.hex_e5.hex_16.Thm_HlawkaDiagonal_v1_HlawkaSchatten_DiagonalConstruction_lpNorm_nonneg
import Theorems.hex_42.hex_d5.Thm_HlawkaDiagonal_v1_HlawkaSchatten_DiagonalConstruction_powerResidual_radial
import Theorems.hex_df.hex_3b.Thm_HlawkaDiagonal_v1_HlawkaSchatten_DiagonalConstruction_powerSum_eq_lpNorm_rpow
import Theorems.hex_8d.hex_d0.Thm_HlawkaDiagonal_v1_HlawkaSchatten_DiagonalConstruction_powerSum_pos
namespace HlawkaDiagonal_v1.HlawkaSchatten.DiagonalConstruction
end HlawkaDiagonal_v1.HlawkaSchatten.DiagonalConstruction
set_option autoImplicit false
open scoped BigOperators Topology ContDiff

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Calculus
open HlawkaSchatten.DiagonalConstruction
variable {ι : Type*} [Fintype ι]
/-- The original norm-square curvature expression is bounded at every nonzero vector. -/
theorem _root_.solution {p : ℝ} (hp : 2 < p) (v h : ι → ℝ) (hv : v ≠ 0) :
    _root_.HlawkaSchatten.DiagonalConstruction.normSlope p v h ^ 2 + _root_.HlawkaSchatten.DiagonalConstruction.lpNorm p v * _root_.HlawkaSchatten.DiagonalConstruction.normHessian p v h ≤ (p - 1) * _root_.HlawkaSchatten.DiagonalConstruction.lpNorm p h ^ 2 := by
  let S := _root_.HlawkaSchatten.DiagonalConstruction.powerSum p v
  let M := _root_.HlawkaSchatten.DiagonalConstruction.powerPair p v h
  let Q := _root_.HlawkaSchatten.DiagonalConstruction.powerQuad p v h
  let Z := S ^ (2 / p - 2)
  have hp0 : 0 < p := by linarith only [hp]
  have hS : 0 < S := powerSum_pos hp0 hv
  have hN : _root_.HlawkaSchatten.DiagonalConstruction.lpNorm p v = S ^ (1 / p) := by
    simp only [_root_.HlawkaSchatten.DiagonalConstruction.lpNorm, S, _root_.HlawkaSchatten.DiagonalConstruction.powerSum, Real.norm_eq_abs]
  have hproduct : _root_.HlawkaSchatten.DiagonalConstruction.lpNorm p v * S ^ (1 / p - 1) = S * Z := by
    calc
      _ = S ^ (1 / p + (1 / p - 1)) := by rw [hN, Real.rpow_add hS]
      _ = S ^ (1 + (2 / p - 2)) := by congr 1; ring
      _ = S * Z := by rw [Real.rpow_add hS, Real.rpow_one]
  have hSZ : S ^ (2 / p - 1) = S * Z := by
    calc
      _ = S ^ (1 + (2 / p - 2)) := by congr 1; ring
      _ = S * Z := by rw [Real.rpow_add hS, Real.rpow_one]
  have hsq : (S ^ (1 / p - 1)) ^ 2 = Z := by
    rw [pow_two, ← Real.rpow_add hS]
    change S ^ (1 / p - 1 + (1 / p - 1)) = S ^ (2 / p - 2)
    congr 1
    ring
  have hSlope : _root_.HlawkaSchatten.DiagonalConstruction.normSlope p v h ^ 2 = Z * M ^ 2 := by
    simp only [_root_.HlawkaSchatten.DiagonalConstruction.normSlope, mul_pow]
    rw [hsq]
  have hHess : _root_.HlawkaSchatten.DiagonalConstruction.lpNorm p v * _root_.HlawkaSchatten.DiagonalConstruction.normHessian p v h =
      (p - 1) * (_root_.HlawkaSchatten.DiagonalConstruction.lpNorm p v * S ^ (1 / p - 1)) * (Q - M ^ 2 / S) := by
    rw [_root_.HlawkaSchatten.DiagonalConstruction.normHessian, powerResidual_radial hp v h hv]
    change _root_.HlawkaSchatten.DiagonalConstruction.lpNorm p v * ((p - 1) * S ^ (1 / p - 1) * (Q - M ^ 2 / S)) = _
    ring
  have hid : _root_.HlawkaSchatten.DiagonalConstruction.normSlope p v h ^ 2 + _root_.HlawkaSchatten.DiagonalConstruction.lpNorm p v * _root_.HlawkaSchatten.DiagonalConstruction.normHessian p v h =
      (p - 1) * S ^ (2 / p - 1) * Q - (p - 2) * Z * M ^ 2 := by
    rw [hSlope, hHess, hproduct, hSZ]
    field_simp [hS.ne']
    <;> ring
  have hnegative : 0 ≤ (p - 2) * Z * M ^ 2 :=
    mul_nonneg (mul_nonneg (sub_pos.mpr hp).le (Real.rpow_pos_of_pos hS _).le) (sq_nonneg M)
  have hfirst : _root_.HlawkaSchatten.DiagonalConstruction.normSlope p v h ^ 2 + _root_.HlawkaSchatten.DiagonalConstruction.lpNorm p v * _root_.HlawkaSchatten.DiagonalConstruction.normHessian p v h ≤
      (p - 1) * S ^ (2 / p - 1) * Q := by rw [hid]; linarith only [hnegative]
  have hholder := powerQuad_le_holder hp v h
  have hweighted := mul_le_mul_of_nonneg_left hholder
    (mul_nonneg (by linarith only [hp] : 0 ≤ p - 1) (Real.rpow_pos_of_pos hS (2 / p - 1)).le)
  have hexp : S ^ (2 / p - 1) * S ^ ((p - 2) / p) = 1 := by
    rw [← Real.rpow_add hS]
    have he : 2 / p - 1 + (p - 2) / p = 0 := by field_simp [hp0.ne']; ring
    rw [he, Real.rpow_zero]
  have hnorm : _root_.HlawkaSchatten.DiagonalConstruction.powerSum p h ^ (2 / p) = _root_.HlawkaSchatten.DiagonalConstruction.lpNorm p h ^ 2 := by
    rw [powerSum_eq_lpNorm_rpow hp0, ← Real.rpow_mul (lpNorm_nonneg p h)]
    have he : p * (2 / p) = (2 : ℝ) := by field_simp [hp0.ne']
    rw [he, Real.rpow_two]
  have hfinish : (p - 1) * S ^ (2 / p - 1) *
      (S ^ ((p - 2) / p) * _root_.HlawkaSchatten.DiagonalConstruction.powerSum p h ^ (2 / p)) = (p - 1) * _root_.HlawkaSchatten.DiagonalConstruction.lpNorm p h ^ 2 := by
    calc
      _ = (p - 1) * (S ^ (2 / p - 1) * S ^ ((p - 2) / p)) * _root_.HlawkaSchatten.DiagonalConstruction.powerSum p h ^ (2 / p) := by ring
      _ = _ := by rw [hexp, mul_one, hnorm]
  exact hfirst.trans (hweighted.trans_eq hfinish)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Calculus
