-- Prove2me | solution 1 for HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.log_tangent_quadratic_upper
-- status  : ACCEPTED   (prove)
-- author  : @savarin
-- created : 2026-12-18T04:33:39.133641+00:00
-- url     : https://prove2.me/submissions/756b989d-89f4-4998-ac78-252dace967ac

import Definitions.hex_54.hex_64.Def_HlawkaDiagonal_v1_Data_FinalSupport_AboveExponent_Calculus_LogTangentQuadratic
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

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent

/-- The original tangent reserve has its exact signed derivative on the positive ray. -/
private theorem logTangentReserve_hasDerivAt {m W x : ℝ} (hm : 0 < m) (hx : 0 < x) :
    HasDerivAt (logTangentReserve m W) ((x - W) * (x - m) / (m * x)) x := by
  have h := ((((((hasDerivAt_id x).sub_const W).pow 2).div_const (2 * m)).sub
    (hasDerivAt_id x)).add_const W).add
      (((Real.hasDerivAt_log hx.ne').sub_const (Real.log W)).const_mul W)
  convert! h using 1 <;> dsimp [logTangentReserve] <;>
    field_simp [hm.ne', hx.ne'] <;> ring
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent

/-- The original logarithmic tangent defect is bounded by the SAME quadratic reserve. -/
theorem _root_.solution {m W r : ℝ} (hm : 0 < m) (hW : m ≤ W) (hr : m ≤ r) :
    r - W - W * (Real.log r - Real.log W) ≤ (r - W) ^ 2 / (2 * m) := by
  have hd (x : ℝ) (hx : m ≤ x) := logTangentReserve_hasDerivAt (W := W) hm (hm.trans_le hx)
  have hz : logTangentReserve m W W = 0 := by simp [logTangentReserve]
  have hmin : 0 ≤ logTangentReserve m W r := by
    by_cases hWr : W ≤ r
    · have hmono : MonotoneOn (logTangentReserve m W) (Set.Ici W) := by
        apply monotoneOn_of_deriv_nonneg (convex_Ici W)
        · intro x hx
          exact (hd x (hW.trans hx)).continuousAt.continuousWithinAt
        · intro x hx
          exact (hd x (hW.trans (interior_subset hx))).differentiableAt.differentiableWithinAt
        · intro x hx
          have hxW : W ≤ x := interior_subset hx
          have hxm : m ≤ x := hW.trans hxW
          rw [(hd x hxm).deriv]
          exact div_nonneg (mul_nonneg (sub_nonneg.mpr hxW) (sub_nonneg.mpr hxm))
            (mul_nonneg hm.le (hm.trans_le hxm).le)
      have h := hmono (show W ∈ Set.Ici W from by change W ≤ W; exact le_rfl)
        (show r ∈ Set.Ici W from by change W ≤ r; exact hWr) hWr
      rwa [hz] at h
    · have hrW : r ≤ W := (lt_of_not_ge hWr).le
      have hanti : AntitoneOn (logTangentReserve m W) (Set.Icc m W) := by
        apply antitoneOn_of_deriv_nonpos (convex_Icc m W)
        · intro x hx
          exact (hd x hx.1).continuousAt.continuousWithinAt
        · intro x hx
          exact (hd x (interior_subset hx).1).differentiableAt.differentiableWithinAt
        · intro x hx
          have hxm : m ≤ x := (interior_subset hx).1
          have hxW : x ≤ W := (interior_subset hx).2
          rw [(hd x hxm).deriv]
          exact div_nonpos_of_nonpos_of_nonneg
            (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hxW) (sub_nonneg.mpr hxm))
            (mul_nonneg hm.le (hm.trans_le hxm).le)
      have h := hanti (show r ∈ Set.Icc m W from ⟨hr, hrW⟩)
        (show W ∈ Set.Icc m W from ⟨hW, le_rfl⟩) hrW
      rwa [hz] at h
  dsimp only [logTangentReserve] at hmin
  linarith only [hmin]
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent
