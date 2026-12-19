-- Prove2me | solution 1 for HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.rpow_overlap_le
-- status  : ACCEPTED   (prove)
-- author  : @savarin
-- created : 2026-12-17T22:15:48.824424+00:00
-- url     : https://prove2.me/submissions/8ec6c0be-fbdb-41ac-ad29-13c95e62cd50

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

private theorem pair_spread {q a b u v : ℝ} (hq : 1 ≤ q) (hv : 0 ≤ v)
    (hsum : a + b = u + v) (ha : a ≤ u) (hb : b ≤ u) :
    a ^ q + b ^ q ≤ u ^ q + v ^ q := by
  have hva : v ≤ a := by linarith only [hsum, hb]
  have hvu : v ≤ u := hva.trans ha
  rcases eq_or_lt_of_le hvu with he | he
  · subst v
    have hea : a = u := by linarith only [hsum, ha, hb]
    have heb : b = u := by linarith only [hsum, ha, hb]
    rw [hea, heb]
  · have hd : 0 < u - v := sub_pos.mpr he
    let theta := (a - v) / (u - v)
    let eta := (u - a) / (u - v)
    have ht : 0 ≤ theta := div_nonneg (sub_nonneg.mpr hva) hd.le
    have he' : 0 ≤ eta := div_nonneg (sub_nonneg.mpr ha) hd.le
    have hsumt : theta + eta = 1 := by dsimp only [theta, eta]; field_simp [hd.ne']; ring
    have heqA : eta * v + theta * u = a := by dsimp only [theta, eta]; field_simp [hd.ne']; ring
    have heqB : theta * v + eta * u = b := by
      have hb' : b = u + v - a := by linarith only [hsum]
      rw [hb']
      dsimp only [theta, eta]
      field_simp [hd.ne']
      ring
    have hca := (convexOn_rpow hq).2 hv (hv.trans hvu)
      he' ht (by linarith only [hsumt] : eta + theta = 1)
    have hcb := (convexOn_rpow hq).2 hv (hv.trans hvu) ht he' hsumt
    simp only [smul_eq_mul, heqA, heqB] at hca hcb
    have hid : eta * v ^ q + theta * u ^ q + (theta * v ^ q + eta * u ^ q) =
        u ^ q + v ^ q := by
      calc
        _ = (theta + eta) * (u ^ q + v ^ q) := by ring
        _ = _ := by rw [hsumt, one_mul]
    exact hid ▸ add_le_add hca hcb
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent

/-- Retaining a common smaller coordinate yields the exact convex power overlap bound. -/
theorem _root_.solution {q a b h : ℝ} (hq : 1 ≤ q) (hh : 0 ≤ h)
    (hha : h ≤ a) (hhb : h ≤ b) :
    a ^ q + b ^ q - h ^ q ≤ (a + b - h) ^ q := by
  have he := pair_spread (q := q) (a := a) (b := b) (u := a + b - h) (v := h)
    hq hh (by ring) (by linarith only [hhb]) (by linarith only [hha])
  linarith only [he]
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent
