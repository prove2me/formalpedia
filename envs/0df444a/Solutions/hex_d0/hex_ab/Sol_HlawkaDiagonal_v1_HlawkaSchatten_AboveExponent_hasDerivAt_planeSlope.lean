-- Prove2me | solution 1 for HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.hasDerivAt_planeSlope
-- status  : ACCEPTED   (prove)
-- author  : @savarin
-- created : 2026-12-17T22:14:02.442439+00:00
-- url     : https://prove2.me/submissions/4a7b7c5c-bab8-4ae5-b748-3155a8b2fad5

import Definitions.hex_44.hex_6d.Def_HlawkaDiagonal_v1_Data_FinalSupport_AboveExponent_Reduction_PlaneKernel
import Definitions.hex_1b.hex_9c.Def_HlawkaSchatten_ScalarBregman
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
import Theorems.hex_e7.hex_cb.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_Calculus_hasDerivAt_signedPowerSlope
import Theorems.hex_a8.hex_26.Thm_HlawkaSchatten_powerGradient_mul_self
namespace HlawkaDiagonal_v1.HlawkaSchatten
end HlawkaDiagonal_v1.HlawkaSchatten
namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Calculus
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Calculus
set_option autoImplicit false
open scoped BigOperators Topology ContDiff

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent
open HlawkaSchatten Calculus
private theorem plane_abs_euler {p : ℝ} (hp : 0 < p) (t : ℝ) :
    (|t| ^ (p - 2) * t) * t = |t| ^ p := by
  have h := _root_.HlawkaSchatten.powerGradient_mul_self hp t
  unfold _root_.HlawkaSchatten.powerGradient _root_.HlawkaSchatten.powerPotential at h
  calc
    _ = p * (|t| ^ p / p) := h
    _ = |t| ^ p := by field_simp
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent
open HlawkaSchatten Calculus
theorem _root_.solution {p : ℝ} (hp : 2 < p) (t : ℝ) :
    HasDerivAt (planeSlope p) (2 * planeDensity p t) t := by
  have hp0 : 0 < p := by linarith
  have hb : 0 < 1 + |t| ^ p := by positivity
  have hbase := (hasDerivAt_abs_rpow t (by linarith : 1 < p)).const_add 1
  have hf := hbase.rpow_const (p := 1 / p - 1) (Or.inl hb.ne')
  have h := (hasDerivAt_signedPowerSlope hp t).mul hf
  have hstep : (1 + |t| ^ p) ^ (1 / p - 1) =
      (1 + |t| ^ p) ^ (1 / p - 2) * (1 + |t| ^ p) := by
    rw [← Real.rpow_add_one hb.ne']
    congr 1
    ring
  have hsq : (|t| ^ (p - 2) * t) ^ 2 = |t| ^ (p - 2) * |t| ^ p := by
    calc
      _ = |t| ^ (p - 2) * ((|t| ^ (p - 2) * t) * t) := by ring
      _ = _ := by rw [plane_abs_euler hp0]
  have he : (p - 1) * |t| ^ (p - 2) * (1 + |t| ^ p) ^ (1 / p - 1) +
      (|t| ^ (p - 2) * t) *
        ((p * |t| ^ (p - 2) * t) * (1 / p - 1) *
          (1 + |t| ^ p) ^ (1 / p - 1 - 1)) = 2 * planeDensity p t := by
    rw [show 1 / p - 1 - 1 = 1 / p - 2 by ring, hstep]
    calc
      _ = (p - 1) * (1 + |t| ^ p) ^ (1 / p - 2) *
          (|t| ^ (p - 2) * (1 + |t| ^ p) - (|t| ^ (p - 2) * t) ^ 2) := by
        field_simp [hp0.ne']
        ring
      _ = (p - 1) * (1 + |t| ^ p) ^ (1 / p - 2) * |t| ^ (p - 2) := by
        rw [hsq]
        ring
      _ = 2 * planeDensity p t := by unfold planeDensity; ring
  convert! h using 1
  exact he.symm
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent
