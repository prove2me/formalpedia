-- Prove2me | solution 1 for HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.oneT_side_family_bound
-- status  : ACCEPTED   (prove)
-- author  : @savarin
-- created : 2026-12-18T04:22:06.723999+00:00
-- url     : https://prove2.me/submissions/51ab648d-0954-4f24-907e-7a1104cf00ac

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
import Theorems.hex_a7.hex_79.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_oneT_side_cubic_bound
set_option autoImplicit false
open scoped BigOperators Topology ContDiff

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent

/-- The original side family is strict throughout its full closed parameter domain. -/
theorem _root_.solution {a b c D A B d t : ℝ} (ha : 0 < a) (hc : 0 ≤ c) (hcb : c < b)
    (hD : 0 < D) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hMcube : 64 * A ^ 3 ≤ 243 * (D * (b ^ 2 - c ^ 2) / (2 * a ^ 3)))
    (hNsquare : B ^ 2 ≤ D * b / a ^ 2) (hcoeff : 1 < A + B + D / (2 * a))
    (hd : 0 ≤ d) (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    2 * d ^ 2 * (a - (b - c * t) * d) * (1 - t ^ 2) < D * (1 + d) ^ 2 := by
  let E := a - (b - c * t) * d
  have hfac : 0 ≤ 1 - t ^ 2 := by
    have hh := (sq_le_sq₀ ht.1 zero_le_one).mpr ht.2
    nlinarith only [hh]
  have hden : 0 < D * (1 + d) ^ 2 := mul_pos hD (sq_pos_of_pos (by linarith only [hd]))
  change 2 * d ^ 2 * E * (1 - t ^ 2) < D * (1 + d) ^ 2
  by_cases hE : 0 < E
  · have hbct : 0 < b - c * t := by
      have hh := mul_le_mul_of_nonneg_left ht.2 hc
      nlinarith only [hh, hcb]
    let R := (b - c * t) * d / a
    have hR : 0 ≤ R := div_nonneg (mul_nonneg hbct.le hd) ha.le
    have hK : 0 < b + a * R - c * t := by
      have hh := mul_nonneg ha.le hR
      linarith only [hbct, hh]
    have hbar := oneT_side_cubic_bound ha hc hcb hD hA hB hMcube hNsquare hcoeff hR
    have htarget : 2 * a ^ 3 * R ^ 2 * (1 - R) * (1 - t ^ 2) <
        D * (b + a * R - c * t) ^ 2 := by
      rcases eq_or_lt_of_le ht.2 with he | he
      · subst t
        simpa only [one_pow, sub_self, mul_zero] using mul_pos hD (sq_pos_of_pos hK)
      · have hfac' : 0 < 1 - t ^ 2 := by
          have hh := (sq_lt_sq₀ ht.1 zero_le_one).mpr he
          nlinarith only [hh]
        have hm := mul_lt_mul_of_pos_right hbar hfac'
        have hid : D * (b + a * R - c * t) ^ 2 -
            D * ((b + a * R) ^ 2 - c ^ 2) * (1 - t ^ 2) = D * ((b + a * R) * t - c) ^ 2 := by
          ring
        have hh := mul_nonneg hD.le (sq_nonneg ((b + a * R) * t - c))
        nlinarith only [hm, hid, hh]
    have hid : (D * (1 + d) ^ 2 - 2 * d ^ 2 * E * (1 - t ^ 2)) * (b - c * t) ^ 2 =
        D * (b + a * R - c * t) ^ 2 - 2 * a ^ 3 * R ^ 2 * (1 - R) * (1 - t ^ 2) := by
      dsimp only [E, R]
      field_simp [ha.ne']
      <;> ring
    have hpos : 0 < (D * (1 + d) ^ 2 - 2 * d ^ 2 * E * (1 - t ^ 2)) * (b - c * t) ^ 2 := by
      rw [hid]
      exact sub_pos.mpr htarget
    by_contra hn
    have hh := mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (le_of_not_gt hn)) (sq_nonneg (b - c * t))
    exact (not_lt_of_ge hh) hpos
  · have hnonpos := mul_nonpos_of_nonneg_of_nonpos (by positivity : 0 ≤ 2 * d ^ 2) (le_of_not_gt hE)
    exact (mul_nonpos_of_nonpos_of_nonneg hnonpos hfac).trans_lt hden
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent
