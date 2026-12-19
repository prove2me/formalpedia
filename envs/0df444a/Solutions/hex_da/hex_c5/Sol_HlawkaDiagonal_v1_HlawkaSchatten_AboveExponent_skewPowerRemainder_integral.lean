-- Prove2me | solution 1 for HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.skewPowerRemainder_integral
-- status  : ACCEPTED   (prove)
-- author  : @savarin
-- created : 2026-12-17T22:13:28.599034+00:00
-- url     : https://prove2.me/submissions/cd88958a-2dd4-432d-a0ab-034b7af7c0a7

import Definitions.hex_0e.hex_e2.Def_HlawkaDiagonal_v1_Data_AboveExponent_Calculus_PowerRemainder
import Definitions.hex_73.hex_e6.Def_HlawkaDiagonal_v1_Data_AboveExponent_Comparison_SkewSupport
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
namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Calculus
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Calculus
namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Geometry
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Geometry
namespace HlawkaDiagonal_v1.HlawkaSchatten.DiagonalConstruction
end HlawkaDiagonal_v1.HlawkaSchatten.DiagonalConstruction
set_option autoImplicit false
open scoped BigOperators Topology ContDiff


namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction Geometry Calculus
theorem _root_.solution {p : ℝ} (hp : 2 < p) (v x y : ℝ) :
    skewPowerRemainder p v x y =
      (p - 1) * ∫ t in (0 : ℝ)..1,
        (1 - (1 + v) * t) * |y + t * (x - y)| ^ (p - 2) := by
  let F : ℝ → ℝ := fun t => (1 - t) * |y + t * (x - y)| ^ (p - 2)
  let G : ℝ → ℝ := fun t => t * |y + t * (x - y)| ^ (p - 2)
  have hb : Continuous (fun t : ℝ => |y + t * (x - y)| ^ (p - 2)) :=
    (continuous_const.add (continuous_id.mul continuous_const)).abs.rpow_const
      (fun _ => Or.inr (by linarith))
  have hF : IntervalIntegrable F MeasureTheory.volume 0 1 :=
    ((continuous_const.sub continuous_id).mul hb).intervalIntegrable _ _
  have hG : IntervalIntegrable G MeasureTheory.volume 0 1 :=
    (continuous_id.mul hb).intervalIntegrable _ _
  have hreverse : (∫ t in (0 : ℝ)..1,
      (1 - t) * |x + t * (y - x)| ^ (p - 2)) = ∫ t in (0 : ℝ)..1, G t := by
    calc
      _ = ∫ t in (0 : ℝ)..1, G (1 - t) := by
        apply intervalIntegral.integral_congr
        intro t _ht
        dsimp only [G]
        rw [show x + t * (y - x) = y + (1 - t) * (x - y) by ring]
      _ = _ := by
        simpa only [sub_self, sub_zero] using
          (intervalIntegral.integral_comp_sub_left G (a := (0 : ℝ)) (b := 1) 1)
  unfold skewPowerRemainder powerRemainder
  rw [hreverse]
  calc
    _ = (p - 1) * ((∫ t in (0 : ℝ)..1, F t) - ∫ t in (0 : ℝ)..1, v * G t) := by
      rw [intervalIntegral.integral_const_mul]
      dsimp only [F]
      ring
    _ = (p - 1) * ∫ t in (0 : ℝ)..1, F t - v * G t := by
      rw [intervalIntegral.integral_sub hF (hG.const_mul v)]
    _ = _ := by
      congr 1
      apply intervalIntegral.integral_congr
      intro t _ht
      dsimp only [F, G]
      ring
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent
