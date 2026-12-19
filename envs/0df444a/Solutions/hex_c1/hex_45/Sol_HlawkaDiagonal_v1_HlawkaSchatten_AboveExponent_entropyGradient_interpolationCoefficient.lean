-- Prove2me | solution 1 for HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.entropyGradient_interpolationCoefficient
-- status  : ACCEPTED   (prove)
-- author  : @savarin
-- created : 2026-12-17T21:55:49.093906+00:00
-- url     : https://prove2.me/submissions/5b387ba0-343e-43b8-bc6c-fb2e5dcd654e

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
open Set
private noncomputable def interpolationLog : ℝ := 2 * Real.log (46 / 33 : ℝ)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent
open Set
private noncomputable def interpolationPerspective (p : ℝ) : ℝ :=
  p * Real.exp (interpolationLog / p)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent
open Set
private noncomputable def interpolationSlope (p : ℝ) : ℝ :=
  Real.exp (interpolationLog / p) * (1 - interpolationLog / p)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent
open Set
private theorem interpolationPerspective_hasDerivAt {p : ℝ} (hp : 0 < p) :
    HasDerivAt interpolationPerspective (interpolationSlope p) p := by
  have he := (((hasDerivAt_const p interpolationLog).div (hasDerivAt_id p) hp.ne').exp)
  convert! (hasDerivAt_id p).mul he using 1 <;>
    simp [interpolationPerspective, interpolationSlope, Pi.div_apply, id_eq]
  all_goals field_simp [hp.ne'] <;> ring
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent
open Set
private theorem interpolationSlope_hasDerivAt {p : ℝ} (hp : 0 < p) :
    HasDerivAt interpolationSlope
      (Real.exp (interpolationLog / p) * interpolationLog ^ 2 / p ^ 3) p := by
  have hd := (hasDerivAt_const p interpolationLog).div (hasDerivAt_id p) hp.ne'
  convert! hd.exp.mul (hd.const_sub 1) using 1 <;>
    simp [interpolationSlope, Pi.div_apply, id_eq]
  all_goals field_simp [hp.ne'] <;> ring
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent
open Set
private theorem interpolationPerspective_convex :
    ConvexOn ℝ (Icc (27 / 10 : ℝ) (17 / 4)) interpolationPerspective := by
  have hpos {p : ℝ} (hp : p ∈ Icc (27 / 10 : ℝ) (17 / 4)) : 0 < p := by
    linarith only [hp.1]
  refine convexOn_of_hasDerivWithinAt2_nonneg (convex_Icc (27 / 10) (17 / 4))
    (fun p hp => (interpolationPerspective_hasDerivAt (hpos hp)).continuousAt.continuousWithinAt)
    (fun p hp => (interpolationPerspective_hasDerivAt (hpos (interior_subset hp))).hasDerivWithinAt)
    (fun p hp => (interpolationSlope_hasDerivAt (hpos (interior_subset hp))).hasDerivWithinAt) ?_
  intro p hp
  have hp0 : 0 < p := hpos (interior_subset hp)
  exact div_nonneg (mul_nonneg (Real.exp_pos _).le (sq_nonneg _)) (pow_nonneg hp0.le _)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent
open Set
private theorem interpolationPerspective_power (p : ℝ) :
    Real.exp (interpolationLog / p) = (46 / 33 : ℝ) ^ (2 / p) := by
  rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 46 / 33)]
  congr 1
  dsimp only [interpolationLog]
  ring
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent
open Set
private theorem interpolation_low_power :
    (46 / 33 : ℝ) ^ (20 / 27 : ℝ) ≤ (2285 / 1782 : ℝ) := by
  apply (Real.rpow_le_rpow_iff
    (Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 46 / 33) (20 / 27 : ℝ))
    (by norm_num : (0 : ℝ) ≤ 2285 / 1782) (by norm_num : (0 : ℝ) < 27)).mp
  rw [← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 46 / 33)]
  norm_num
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent
open Set
private theorem interpolation_high_power :
    (46 / 33 : ℝ) ^ (8 / 17 : ℝ) ≤ (439 / 374 : ℝ) := by
  apply (Real.rpow_le_rpow_iff
    (Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 46 / 33) (8 / 17 : ℝ))
    (by norm_num : (0 : ℝ) ≤ 439 / 374) (by norm_num : (0 : ℝ) < 17)).mp
  rw [← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 46 / 33)]
  norm_num
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent
open Set
private theorem interpolation_endpoints :
    (33 / 50 : ℝ) * interpolationPerspective (27 / 10) ≤
      (13 / 20) * (27 / 10) + 53 / 100 ∧
    (33 / 50 : ℝ) * interpolationPerspective (17 / 4) ≤
      (13 / 20) * (17 / 4) + 53 / 100 := by
  constructor
  · dsimp only [interpolationPerspective]
    rw [interpolationPerspective_power]
    norm_num
    nlinarith only [interpolation_low_power]
  · dsimp only [interpolationPerspective]
    rw [interpolationPerspective_power]
    norm_num
    nlinarith only [interpolation_high_power]
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent
open Set
/-- The original scalar coefficient on its entire closed exponent interval. -/
theorem _root_.solution {p : ℝ}
    (hp : p ∈ Set.Icc (27 / 10 : ℝ) (17 / 4)) :
    (33 / 50 : ℝ) * p * (46 / 33 : ℝ) ^ (2 / p) ≤ (13 / 20 : ℝ) * p + 53 / 100 := by
  let a : ℝ := ((17 / 4 : ℝ) - p) / ((17 / 4 : ℝ) - 27 / 10)
  let b : ℝ := (p - (27 / 10 : ℝ)) / ((17 / 4 : ℝ) - 27 / 10)
  have ha : 0 ≤ a := div_nonneg (sub_nonneg.mpr hp.2) (by norm_num)
  have hb : 0 ≤ b := div_nonneg (sub_nonneg.mpr hp.1) (by norm_num)
  have hab : a + b = 1 := by dsimp only [a, b]; ring
  have hcomb : a * (27 / 10 : ℝ) + b * (17 / 4) = p := by dsimp only [a, b]; ring
  have hcv : interpolationPerspective (a * (27 / 10 : ℝ) + b * (17 / 4)) ≤
      a * interpolationPerspective (27 / 10) + b * interpolationPerspective (17 / 4) :=
    interpolationPerspective_convex.2 (by norm_num) (by norm_num) ha hb hab
  rw [hcomb] at hcv
  obtain ⟨hlo, hhi⟩ := interpolation_endpoints
  have hscale := mul_le_mul_of_nonneg_left hcv (by norm_num : (0 : ℝ) ≤ 33 / 50)
  have hleft := mul_le_mul_of_nonneg_left hlo ha
  have hright := mul_le_mul_of_nonneg_left hhi hb
  have hsum : (33 / 50 : ℝ) * interpolationPerspective p ≤ (13 / 20 : ℝ) * p + 53 / 100 := by
    have he : a * ((13 / 20 : ℝ) * (27 / 10) + 53 / 100) +
        b * ((13 / 20 : ℝ) * (17 / 4) + 53 / 100) = (13 / 20 : ℝ) * p + 53 / 100 := by
      calc
        _ = (13 / 20 : ℝ) * (a * (27 / 10) + b * (17 / 4)) + (53 / 100) * (a + b) := by ring
        _ = (13 / 20 : ℝ) * p + 53 / 100 := by rw [hcomb, hab]; ring
    nlinarith only [hscale, hleft, hright, he]
  dsimp only [interpolationPerspective] at hsum
  rw [interpolationPerspective_power] at hsum
  nlinarith only [hsum]
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent
