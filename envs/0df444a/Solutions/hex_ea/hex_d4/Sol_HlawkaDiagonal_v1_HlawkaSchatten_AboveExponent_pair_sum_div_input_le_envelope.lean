-- Prove2me | solution 1 for HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.pair_sum_div_input_le_envelope
-- status  : ACCEPTED   (prove)
-- author  : @savarin
-- created : 2026-12-17T22:26:11.775436+00:00
-- url     : https://prove2.me/submissions/172ee15e-193d-463e-8471-c58baa2421c8

import Definitions.hex_09.hex_25.Def_HlawkaDiagonal_v1_Data_AboveExponent_Foundation_Defs
import Definitions.hex_ca.hex_99.Def_HlawkaDiagonal_v1_Data_FinalSupport_DiagonalConstruction_ScalarBounds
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
import Theorems.hex_ad.hex_25.Thm_HlawkaDiagonal_v1_HlawkaSchatten_DiagonalConstruction_lpNorm_pos
import Theorems.hex_10.hex_01.Thm_HlawkaDiagonal_v1_HlawkaSchatten_DiagonalConstruction_lpNorm_smul
import Theorems.hex_e1.hex_70.Thm_HlawkaDiagonal_v1_HlawkaSchatten_DiagonalConstruction_normalized_pair_sum_le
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
/-- The existing weighted inequality gives the original envelope at arbitrary positive input sum. -/
theorem _root_.solution {ι : Type*} [Fintype ι] {p : ℝ} (hp : 1 < p)
    (x y z : ι → ℝ) (hx : x ≠ 0) (hy : y ≠ 0) (hz : z ≠ 0) :
    let S := inputSizeSum (_root_.HlawkaSchatten.DiagonalConstruction.lpNorm p) x y z
    pairSizeSum (_root_.HlawkaSchatten.DiagonalConstruction.lpNorm p) x y z / S ≤ 2 * scalarEnvelopeRoot p (_root_.HlawkaSchatten.DiagonalConstruction.lpNorm p (x + y + z) / S) := by
  let S := inputSizeSum (_root_.HlawkaSchatten.DiagonalConstruction.lpNorm p) x y z
  let c := S⁻¹
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hS : 0 < S := add_pos (add_pos (lpNorm_pos hp0 hx) (lpNorm_pos hp0 hy)) (lpNorm_pos hp0 hz)
  have hc : 0 < c := inv_pos.mpr hS
  have hnormal : _root_.HlawkaSchatten.DiagonalConstruction.lpNorm p (c • x) + _root_.HlawkaSchatten.DiagonalConstruction.lpNorm p (c • y) + _root_.HlawkaSchatten.DiagonalConstruction.lpNorm p (c • z) = 1 := by
    simp only [lpNorm_smul hp0, abs_of_pos hc]
    rw [← mul_add, ← mul_add]
    exact inv_mul_cancel₀ hS.ne'
  have h := normalized_pair_sum_le hp (c • x) (c • y) (c • z)
    (smul_ne_zero hc.ne' hx) (smul_ne_zero hc.ne' hy) (smul_ne_zero hc.ne' hz) hnormal
  simp only [← smul_add, lpNorm_smul hp0, abs_of_pos hc] at h
  have hleft : c * _root_.HlawkaSchatten.DiagonalConstruction.lpNorm p (x + y) + c * _root_.HlawkaSchatten.DiagonalConstruction.lpNorm p (x + z) + c * _root_.HlawkaSchatten.DiagonalConstruction.lpNorm p (y + z) =
      pairSizeSum (_root_.HlawkaSchatten.DiagonalConstruction.lpNorm p) x y z / S := by dsimp only [pairSizeSum, c]; ring
  have hright : c * _root_.HlawkaSchatten.DiagonalConstruction.lpNorm p (x + y + z) = _root_.HlawkaSchatten.DiagonalConstruction.lpNorm p (x + y + z) / S := by dsimp only [c]; ring
  rw [hleft, hright] at h
  exact h
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent
