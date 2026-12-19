-- Prove2me | solution 1 for HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.actualReciprocalUpperCurve_drift_reserve
-- status  : ACCEPTED   (prove)
-- author  : @savarin
-- created : 2026-12-17T22:15:29.238165+00:00
-- url     : https://prove2.me/submissions/88c7acd5-e5ad-4cde-b4c2-9e05a3f60c43

import Definitions.hex_28.hex_db.Def_HlawkaDiagonal_v1_Data_FinalSupport_AboveExponent_Reduction_TrialCurveValues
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
namespace HlawkaDiagonal_v1.HlawkaSchatten.DiagonalConstruction
end HlawkaDiagonal_v1.HlawkaSchatten.DiagonalConstruction
set_option autoImplicit false
open scoped BigOperators Topology ContDiff

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction
private theorem deficit_chord {a b d e p : ℝ} (ha : 1 < a) (hab : a < b)
    (hde : d ≤ e) (hp : p ∈ Set.Icc a b) :
    d + (e - d) * (p - a) / (b - a) ≤
      1 - reciprocalCurveAffine (a - 1) (b - 1) (1 - d) (1 - e) p := by
  have ha1 : 0 < a - 1 := sub_pos.mpr ha
  have hb1 : 0 < b - 1 := by linarith only [ha, hab]
  have hp1 : 0 < p - 1 := by linarith only [ha, hp.1]
  have hba : 0 < b - a := sub_pos.mpr hab
  have hrec : 1 / (b - 1) - 1 / (a - 1) ≠ 0 :=
    sub_ne_zero.mpr (ne_of_lt (one_div_lt_one_div_of_lt ha1 (by linarith only [hab])))
  have he : (1 - reciprocalCurveAffine (a - 1) (b - 1) (1 - d) (1 - e) p) -
      (d + (e - d) * (p - a) / (b - a)) =
      (e - d) * (p - a) * (b - p) / ((b - a) * (p - 1)) := by
    unfold reciprocalCurveAffine
    field_simp [ha1.ne', hb1.ne', hp1.ne', hba.ne', hrec]
    <;> field_simp [sub_ne_zero.mpr (ne_of_lt hab)]
    <;> ring
  have hn : 0 ≤ (e - d) * (p - a) * (b - p) / ((b - a) * (p - 1)) :=
    div_nonneg (mul_nonneg (mul_nonneg (sub_nonneg.mpr hde) (sub_nonneg.mpr hp.1))
      (sub_nonneg.mpr hp.2)) (mul_pos hba hp1).le
  linarith only [he, hn]
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction
private theorem reserve0 {p : ℝ} (hp : p ∈ Set.Icc (29 / 10 : ℝ) (16 / 5 : ℝ)) :
    (19 / 69 : ℝ) * (p / (5419 / 2000) - 1) *
      ((107 / 50 : ℝ) + (39 / 40) * ((271 / 100 : ℝ) + p)) <
      (p - (11 / 20) * (p / (5419 / 2000) - 1)) *
        ((543 / 10000 : ℝ) + ((1373 / 10000 : ℝ) - (543 / 10000 : ℝ)) * (p - (29 / 10 : ℝ)) / ((16 / 5 : ℝ) - (29 / 10 : ℝ))) := by
  have he : (p - (11 / 20) * (p / (5419 / 2000) - 1)) *
        ((543 / 10000 : ℝ) + ((1373 / 10000 : ℝ) - (543 / 10000 : ℝ)) * (p - (29 / 10 : ℝ)) / ((16 / 5 : ℝ) - (29 / 10 : ℝ))) -
      (19 / 69) * (p / (5419 / 2000) - 1) *
        ((107 / 50) + (39 / 40) * ((271 / 100) + p)) - (1 / 200) =
      (75873929 / 2243466000 : ℝ) * ((16 / 5 : ℝ) - p) ^ 2 +
      (235418147 / 1121733000 : ℝ) * (p - (29 / 10 : ℝ)) * ((16 / 5 : ℝ) - p) +
      (5338885 / 17947728 : ℝ) * (p - (29 / 10 : ℝ)) ^ 2 := by ring
  have hmid : 0 ≤ (p - (29 / 10 : ℝ)) * ((16 / 5 : ℝ) - p) :=
    mul_nonneg (sub_nonneg.mpr hp.1) (sub_nonneg.mpr hp.2)
  nlinarith only [he, hmid, sq_nonneg ((16 / 5 : ℝ) - p), sq_nonneg (p - (29 / 10 : ℝ))]
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction
private theorem reserve1 {p : ℝ} (hp : p ∈ Set.Icc (16 / 5 : ℝ) (18 / 5 : ℝ)) :
    (19 / 69 : ℝ) * (p / (5419 / 2000) - 1) *
      ((107 / 50 : ℝ) + (39 / 40) * ((271 / 100 : ℝ) + p)) <
      (p - (11 / 20) * (p / (5419 / 2000) - 1)) *
        ((1373 / 10000 : ℝ) + ((117 / 500 : ℝ) - (1373 / 10000 : ℝ)) * (p - (16 / 5 : ℝ)) / ((18 / 5 : ℝ) - (16 / 5 : ℝ))) := by
  have he : (p - (11 / 20) * (p / (5419 / 2000) - 1)) *
        ((1373 / 10000 : ℝ) + ((117 / 500 : ℝ) - (1373 / 10000 : ℝ)) * (p - (16 / 5 : ℝ)) / ((18 / 5 : ℝ) - (16 / 5 : ℝ))) -
      (19 / 69) * (p / (5419 / 2000) - 1) *
        ((107 / 50) + (39 / 40) * ((271 / 100) + p)) - (1 / 200) =
      (5338885 / 31907072 : ℝ) * ((18 / 5 : ℝ) - p) ^ 2 +
      (183540463 / 520224000 : ℝ) * (p - (16 / 5 : ℝ)) * ((18 / 5 : ℝ) - p) +
      (333916187 / 1196515200 : ℝ) * (p - (16 / 5 : ℝ)) ^ 2 := by ring
  have hmid : 0 ≤ (p - (16 / 5 : ℝ)) * ((18 / 5 : ℝ) - p) :=
    mul_nonneg (sub_nonneg.mpr hp.1) (sub_nonneg.mpr hp.2)
  nlinarith only [he, hmid, sq_nonneg ((18 / 5 : ℝ) - p), sq_nonneg (p - (16 / 5 : ℝ))]
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction
private theorem reserve2 {p : ℝ} (hp : p ∈ Set.Icc (18 / 5 : ℝ) (17 / 4 : ℝ)) :
    (19 / 69 : ℝ) * (p / (5419 / 2000) - 1) *
      ((107 / 50 : ℝ) + (39 / 40) * ((271 / 100 : ℝ) + p)) <
      (p - (11 / 20) * (p / (5419 / 2000) - 1)) *
        ((117 / 500 : ℝ) + ((179 / 500 : ℝ) - (117 / 500 : ℝ)) * (p - (18 / 5 : ℝ)) / ((17 / 4 : ℝ) - (18 / 5 : ℝ))) := by
  have he : (p - (11 / 20) * (p / (5419 / 2000) - 1)) *
        ((117 / 500 : ℝ) + ((179 / 500 : ℝ) - (117 / 500 : ℝ)) * (p - (18 / 5 : ℝ)) / ((17 / 4 : ℝ) - (18 / 5 : ℝ))) -
      (19 / 69) * (p / (5419 / 2000) - 1) *
        ((107 / 50) + (39 / 40) * ((271 / 100) + p)) - (1 / 200) =
      (333916187 / 3159547950 : ℝ) * ((17 / 4 : ℝ) - p) ^ 2 +
      (219757823 / 3159547950 : ℝ) * (p - (18 / 5 : ℝ)) * ((17 / 4 : ℝ) - p) +
      (8860478 / 526591325 : ℝ) * (p - (18 / 5 : ℝ)) ^ 2 := by ring
  have hmid : 0 ≤ (p - (18 / 5 : ℝ)) * ((17 / 4 : ℝ) - p) :=
    mul_nonneg (sub_nonneg.mpr hp.1) (sub_nonneg.mpr hp.2)
  nlinarith only [he, hmid, sq_nonneg ((17 / 4 : ℝ) - p), sq_nonneg (p - (18 / 5 : ℝ))]
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction
/-- Exact rational quadratic reserves pay all three upper knot intervals. -/
theorem _root_.solution {p : ℝ} (hp : (29 / 10 : ℝ) < p)
    (hp4 : p ≤ (17 / 4 : ℝ)) :
    (19 / 69 : ℝ) * (p / (5419 / 2000) - 1) *
      ((107 / 50 : ℝ) + (39 / 40) * ((271 / 100 : ℝ) + p)) <
      (p - (11 / 20) * (p / (5419 / 2000) - 1)) * (1 - actualReciprocalUpperCurve p) := by
  have h0 : ¬p - 1 ≤ (19 / 10 : ℝ) := by linarith only [hp]
  have hfactor : 0 ≤ p - (11 / 20) * (p / (5419 / 2000) - 1) := by
    linarith only [hp]
  by_cases h1 : p - 1 ≤ (11 / 5 : ℝ)
  · have hmem : p ∈ Set.Icc (29 / 10 : ℝ) (16 / 5) := ⟨hp.le, by linarith only [h1]⟩
    have hc := deficit_chord (d := (543 / 10000 : ℝ)) (e := (1373 / 10000 : ℝ))
      (by norm_num : (1 : ℝ) < 29 / 10) (by norm_num : (29 / 10 : ℝ) < 16 / 5)
      (by norm_num) hmem
    norm_num only [show (29 / 10 : ℝ) - 1 = 19 / 10 by norm_num,
      show (16 / 5 : ℝ) - 1 = 11 / 5 by norm_num,
      show (1 : ℝ) - 543 / 10000 = 9457 / 10000 by norm_num,
      show (1 : ℝ) - 1373 / 10000 = 8627 / 10000 by norm_num] at hc
    simpa only [actualReciprocalUpperCurve, if_neg h0, if_pos h1] using
      (reserve0 hmem).trans_le (mul_le_mul_of_nonneg_left (by convert! hc using 1 <;> ring) hfactor)
  by_cases h2 : p - 1 ≤ (13 / 5 : ℝ)
  · have hmem : p ∈ Set.Icc (16 / 5 : ℝ) (18 / 5) :=
      ⟨by linarith only [h1], by linarith only [h2]⟩
    have hc := deficit_chord (d := (1373 / 10000 : ℝ)) (e := (117 / 500 : ℝ))
      (by norm_num : (1 : ℝ) < 16 / 5) (by norm_num : (16 / 5 : ℝ) < 18 / 5)
      (by norm_num) hmem
    norm_num only [show (16 / 5 : ℝ) - 1 = 11 / 5 by norm_num,
      show (18 / 5 : ℝ) - 1 = 13 / 5 by norm_num,
      show (1 : ℝ) - 1373 / 10000 = 8627 / 10000 by norm_num,
      show (1 : ℝ) - 117 / 500 = 383 / 500 by norm_num] at hc
    simpa only [actualReciprocalUpperCurve, if_neg h0, if_neg h1, if_pos h2] using
      (reserve1 hmem).trans_le (mul_le_mul_of_nonneg_left (by convert! hc using 1 <;> ring) hfactor)
  · have hmem : p ∈ Set.Icc (18 / 5 : ℝ) (17 / 4) := ⟨by linarith only [h2], hp4⟩
    have hc := deficit_chord (d := (117 / 500 : ℝ)) (e := (179 / 500 : ℝ))
      (by norm_num : (1 : ℝ) < 18 / 5) (by norm_num : (18 / 5 : ℝ) < 17 / 4)
      (by norm_num) hmem
    norm_num only [show (18 / 5 : ℝ) - 1 = 13 / 5 by norm_num,
      show (17 / 4 : ℝ) - 1 = 13 / 4 by norm_num,
      show (1 : ℝ) - 117 / 500 = 383 / 500 by norm_num,
      show (1 : ℝ) - 179 / 500 = 321 / 500 by norm_num] at hc
    simpa only [actualReciprocalUpperCurve, if_neg h0, if_neg h1, if_neg h2] using
      (reserve2 hmem).trans_le (mul_le_mul_of_nonneg_left (by convert! hc using 1 <;> ring) hfactor)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent
