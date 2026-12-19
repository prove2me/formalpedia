-- Prove2me | solution 1 for HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.curveRowCheck_cost_negative
-- status  : ACCEPTED   (prove)
-- author  : @savarin
-- created : 2026-12-17T22:26:05.058336+00:00
-- url     : https://prove2.me/submissions/6ede7b00-a0e4-472d-852e-d85f65e3dee9

import Definitions.hex_23.hex_6d.Def_HlawkaDiagonal_v1_Bounds
import Definitions.hex_5d.hex_45.Def_HlawkaDiagonal_v1_Data_AboveExponent_Cyclic_CostValues
import Definitions.hex_e9.hex_d3.Def_HlawkaDiagonal_v1_Data_FinalSupport_AboveExponent_Checks_CurveTrial
import Definitions.hex_28.hex_db.Def_HlawkaDiagonal_v1_Data_FinalSupport_AboveExponent_Reduction_TrialCurveValues
import Definitions.hex_01.hex_0a.Def_HlawkaDiagonal_v1_IntervalPredicates
import Definitions.hex_f1.hex_24.Def_HlawkaSchatten_DiagonalConstruction_Basic
import Definitions.hex_c4.hex_c4.Def_HlawkaSchatten_DiagonalConstruction_Cyclic
import Definitions.hex_b1.hex_33.Def_HlawkaSchatten_DiagonalConstruction_CyclicWitness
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
import Theorems.hex_77.hex_99.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_finitePowerNorm_antitone
import Theorems.hex_5c.hex_2b.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_finitePowerNorm_convex
import Theorems.hex_35.hex_1c.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_positiveRatPowerFence_sound
import Theorems.hex_96.hex_e1.Thm_HlawkaDiagonal_v1_HlawkaSchatten_DiagonalConstruction_lpNorm_cyclicX
import Theorems.hex_2d.hex_99.Thm_HlawkaDiagonal_v1_HlawkaSchatten_DiagonalConstruction_lpNorm_cyclicYZ
import Theorems.hex_10.hex_01.Thm_HlawkaDiagonal_v1_HlawkaSchatten_DiagonalConstruction_lpNorm_smul
namespace HlawkaDiagonal_v1.HlawkaSchatten
end HlawkaDiagonal_v1.HlawkaSchatten
namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.RationalInterval
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.RationalInterval
namespace HlawkaDiagonal_v1.HlawkaSchatten.BelowExponent.Vertex
end HlawkaDiagonal_v1.HlawkaSchatten.BelowExponent.Vertex
namespace HlawkaDiagonal_v1.HlawkaSchatten.DiagonalConstruction
end HlawkaDiagonal_v1.HlawkaSchatten.DiagonalConstruction
set_option autoImplicit false
open scoped BigOperators Topology ContDiff

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction
open HlawkaSchatten.BelowExponent.Vertex
open Checks.RationalInterval
private theorem trialEndpointUpper {p z zp X R : ℚ}
    (hz : positiveRatPowerFence (RatBounds.point z) p 0 zp = true)
    (hx : positiveRatPowerFence (⟨2, 2 + zp⟩ : RatBounds) (1 / p) 0 X = true)
    (hr : positiveRatPowerFence (RatBounds.point 3) (1 / p) 0 R = true) :
    _root_.HlawkaSchatten.DiagonalConstruction.cyclicA (p : ℝ) (z : ℝ) ≤ (X : ℝ) ∧ (3 : ℝ) ^ (1 / (p : ℝ)) ≤ (R : ℝ) := by
  have hzpow := positiveRatPowerFence_sound hz
    (x := (z : ℝ)) (by simp [Contains, RatBounds.point])
  have hinput : Contains (⟨2, 2 + zp⟩ : RatBounds) ((z : ℝ) ^ (p : ℝ) + 2) := by
    constructor
    · change (2 : ℝ) ≤ (z : ℝ) ^ (p : ℝ) + 2
      have hlow : (0 : ℝ) ≤ (z : ℝ) ^ (p : ℝ) := by
        simpa only [Rat.cast_zero] using hzpow.1
      linarith only [hlow]
    · change (z : ℝ) ^ (p : ℝ) + 2 ≤ ((2 + zp : ℚ) : ℝ)
      push_cast
      have hhigh : (z : ℝ) ^ (p : ℝ) ≤ (zp : ℝ) := hzpow.2
      linarith only [hhigh]
  have hX := positiveRatPowerFence_sound hx hinput
  have hR := positiveRatPowerFence_sound hr
    (x := (3 : ℝ)) (by simp [Contains, RatBounds.point])
  constructor
  · simpa only [_root_.HlawkaSchatten.DiagonalConstruction.cyclicA, Rat.cast_div, Rat.cast_one] using hX.2
  · simpa only [Rat.cast_div, Rat.cast_one] using hR.2
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction
open HlawkaSchatten.BelowExponent.Vertex
open Checks.RationalInterval
private theorem trialEndpointLower {p z I Z : ℚ} (hz : z ≤ 1)
    (hi : positiveRatPowerFence (RatBounds.point ((1 - z) / 2)) p I 1 = true)
    (hZ : positiveRatPowerFence (⟨1 + 2 * I, 3⟩ : RatBounds) (1 / p) Z 5 = true) :
    (Z : ℝ) ≤ _root_.HlawkaSchatten.DiagonalConstruction.lpNorm (p : ℝ) ![1, (1 - (z : ℝ)) / 2, (1 - (z : ℝ)) / 2] := by
  have hz' : (z : ℝ) ≤ 1 := by exact_mod_cast hz
  have hh : 0 ≤ (1 - (z : ℝ)) / 2 := by positivity
  have hinner := positiveRatPowerFence_sound hi
    (x := (((1 - z) / 2 : ℚ) : ℝ)) (by simp [Contains, RatBounds.point])
  have hinner' : (I : ℝ) ≤ ((1 - (z : ℝ)) / 2) ^ (p : ℝ) ∧
      ((1 - (z : ℝ)) / 2) ^ (p : ℝ) ≤ 1 := by
    simpa only [Contains, Rat.cast_div, Rat.cast_sub, Rat.cast_one, Rat.cast_ofNat] using hinner
  have hbase : Contains (⟨1 + 2 * I, 3⟩ : RatBounds)
      (1 + 2 * ((1 - (z : ℝ)) / 2) ^ (p : ℝ)) := by
    constructor
    · change ((1 + 2 * I : ℚ) : ℝ) ≤ _
      push_cast
      linarith only [hinner'.1]
    · change _ ≤ (3 : ℝ)
      linarith only [hinner'.2]
  have hbound := positiveRatPowerFence_sound hZ hbase
  have hnorm : _root_.HlawkaSchatten.DiagonalConstruction.lpNorm (p : ℝ) ![1, (1 - (z : ℝ)) / 2, (1 - (z : ℝ)) / 2] =
      (1 + 2 * ((1 - (z : ℝ)) / 2) ^ (p : ℝ)) ^ (1 / (p : ℝ)) := by
    simp [_root_.HlawkaSchatten.DiagonalConstruction.lpNorm, Fin.sum_univ_three, abs_of_nonneg hh]
    congr 1
    ring
  rw [hnorm]
  simpa only [Rat.cast_div, Rat.cast_one] using hbound.1
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction
open HlawkaSchatten.BelowExponent.Vertex
open Checks.RationalInterval
private theorem trialPairNorm {p z : ℝ} (hp : 0 < p) :
    _root_.HlawkaSchatten.DiagonalConstruction.cyclicB p z = 2 * _root_.HlawkaSchatten.DiagonalConstruction.lpNorm p ![1, (1 - z) / 2, (1 - z) / 2] := by
  have he : (2 : ℝ) • ![1, (1 - z) / 2, (1 - z) / 2] = _root_.HlawkaSchatten.DiagonalConstruction.cyclicY z + _root_.HlawkaSchatten.DiagonalConstruction.cyclicZ z := by
    ext i
    fin_cases i <;> simp [_root_.HlawkaSchatten.DiagonalConstruction.cyclicY, _root_.HlawkaSchatten.DiagonalConstruction.cyclicZ, Pi.smul_apply, smul_eq_mul] <;> ring
  have h := lpNorm_smul hp (2 : ℝ) ![1, (1 - z) / 2, (1 - z) / 2]
  rw [he, lpNorm_cyclicYZ] at h
  simpa only [abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)] using h
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction
open HlawkaSchatten.BelowExponent.Vertex
open Checks.RationalInterval
private theorem trialOnesNorm (p : ℝ) :
    _root_.HlawkaSchatten.DiagonalConstruction.lpNorm p (fun _ : Fin 3 => (1 : ℝ)) = (3 : ℝ) ^ (1 / p) := by
  simp [_root_.HlawkaSchatten.DiagonalConstruction.lpNorm, Fin.sum_univ_three]
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction
open HlawkaSchatten.BelowExponent.Vertex
open Checks.RationalInterval
/-- Exact row fences and positive coefficients pay the whole original closed part. -/
theorem _root_.solution {j r : Fin 4} {d : CurveTrialFences}
    (h : curveRowCheck j r d = true) {p : ℝ}
    (hp : p ∈ Set.Icc ((curveLeft j r : ℚ) + 1 : ℝ) ((curveRight j r : ℚ) + 1 : ℝ)) :
    cyclicCostPerInput p
      (reciprocalCurveAffine (curveKnotS j.castSucc : ℝ) (curveKnotS (curveNext j) : ℝ)
        (curveKnotL j.castSucc : ℝ) (curveKnotL (curveNext j) : ℝ) p)
      (curveTrial j r : ℝ) < 0 := by
  have hf := h
  simp only [curveRowCheck, Bool.and_eq_true_iff, decide_eq_true_eq] at hf
  rcases hf with ⟨⟨⟨⟨⟨⟨⟨⟨⟨hd, hz0⟩, hx0⟩, hr0⟩, hz1⟩, hx1⟩, hr1⟩, hi⟩, hZ⟩, hcoef⟩
  rcases hd with ⟨ha0, hab0, hzlo, hzhi, hla0, hla2, hlb0, hlb2⟩
  let a : ℝ := (curveLeft j r : ℝ)
  let b : ℝ := (curveRight j r : ℝ)
  let z : ℝ := (curveTrial j r : ℝ)
  let la : ℝ := (curveValueRat j (curveLeft j r) : ℝ)
  let lb : ℝ := (curveValueRat j (curveRight j r) : ℝ)
  let s := p - 1
  let t := (s - a) / (b - a)
  let ell := reciprocalCurveAffine (curveKnotS j.castSucc : ℝ)
    (curveKnotS (curveNext j) : ℝ) (curveKnotL j.castSucc : ℝ)
    (curveKnotL (curveNext j) : ℝ) p
  have ha : 0 < a := by dsimp [a]; exact_mod_cast ha0
  have hab : a < b := by dsimp [a, b]; exact_mod_cast hab0
  have hzlo' : (1 / 2 : ℝ) ≤ z := by
    have hh := (Rat.cast_le (K := ℝ)).mpr hzlo
    simpa only [Rat.cast_div, Rat.cast_one, Rat.cast_ofNat, z] using hh
  have hzhi' : z ≤ 1 := by dsimp [z]; exact_mod_cast hzhi
  have hznonneg : 0 ≤ z := by linarith only [hzlo']
  have hla : 0 < la ∧ la < 2 := by
    constructor <;> dsimp [la]
    · exact_mod_cast hla0
    · exact_mod_cast hla2
  have hlb : 0 < lb ∧ lb < 2 := by
    constructor <;> dsimp [lb]
    · exact_mod_cast hlb0
    · exact_mod_cast hlb2
  have hp' : a + 1 ≤ p ∧ p ≤ b + 1 := by
    simpa only [Set.mem_Icc, a, b, Rat.cast_add, Rat.cast_one] using hp
  have hs : 0 < s := by dsimp [s]; linarith only [ha, hp'.1]
  have hp0 : 0 < p := by dsimp [s] at hs; linarith only [hs]
  have ht0 : 0 ≤ t := div_nonneg (by dsimp [s]; linarith only [hp'.1]) (sub_pos.mpr hab).le
  have ht1 : t ≤ 1 := by
    apply (div_le_iff₀ (sub_pos.mpr hab)).mpr
    dsimp [s]
    linarith only [hp'.2]
  have hwt : 0 ≤ 1 - t := sub_nonneg.mpr ht1
  have hst : s = (1 - t) * a + t * b := by
    dsimp [t]
    field_simp [(sub_pos.mpr hab).ne']
    ring
  have hpconv : p = (1 - t) * (a + 1) + t * (b + 1) := by
    dsimp [s] at hst
    nlinarith only [hst]
  have hchord (v : Fin 3 → ℝ) :
      _root_.HlawkaSchatten.DiagonalConstruction.lpNorm p v ≤ (1 - t) * _root_.HlawkaSchatten.DiagonalConstruction.lpNorm (a + 1) v + t * _root_.HlawkaSchatten.DiagonalConstruction.lpNorm (b + 1) v := by
    have hc := (finitePowerNorm_convex v).2
      (show a + 1 ∈ Set.Ioi (0 : ℝ) by change 0 < a + 1; linarith only [ha])
      (show b + 1 ∈ Set.Ioi (0 : ℝ) by change 0 < b + 1; linarith only [ha, hab])
      hwt ht0 (show (1 - t) + t = 1 by ring)
    simpa only [smul_eq_mul, ← hpconv] using hc
  have he0 := trialEndpointUpper hz0 hx0 hr0
  have he1 := trialEndpointUpper hz1 hx1 hr1
  have hX0 : _root_.HlawkaSchatten.DiagonalConstruction.cyclicA (a + 1) z ≤ (d.xLeft : ℝ) := by
    simpa only [a, z, Rat.cast_add, Rat.cast_one] using he0.1
  have hX1 : _root_.HlawkaSchatten.DiagonalConstruction.cyclicA (b + 1) z ≤ (d.xRight : ℝ) := by
    simpa only [b, z, Rat.cast_add, Rat.cast_one] using he1.1
  have hR0 : (3 : ℝ) ^ (1 / (a + 1)) ≤ (d.root3Left : ℝ) := by
    simpa only [a, Rat.cast_add, Rat.cast_one] using he0.2
  have hR1 : (3 : ℝ) ^ (1 / (b + 1)) ≤ (d.root3Right : ℝ) := by
    simpa only [b, Rat.cast_add, Rat.cast_one] using he1.2
  let vz : Fin 3 → ℝ := ![1, (1 - z) / 2, (1 - z) / 2]
  have hZb : (d.zLower : ℝ) ≤ _root_.HlawkaSchatten.DiagonalConstruction.lpNorm (b + 1) vz := by
    simpa only [b, z, vz, Rat.cast_add, Rat.cast_one] using trialEndpointLower hzhi hi hZ
  have hZp : (d.zLower : ℝ) ≤ _root_.HlawkaSchatten.DiagonalConstruction.lpNorm p vz :=
    hZb.trans (finitePowerNorm_antitone vz hp0 (by change 0 < b + 1; linarith only [ha, hab]) hp'.2)
  let X0 : ℝ := d.xLeft
  let X1 : ℝ := d.xRight
  let Y0 : ℝ := (2 - z) * (d.root3Left : ℝ) / 3
  let Y1 : ℝ := (2 - z) * (d.root3Right : ℝ) / 3
  let Xbar := (1 - t) * X0 + t * X1
  let Ybar := (1 - t) * Y0 + t * Y1
  let Yp := (2 - z) * (3 : ℝ) ^ (1 / p) / 3
  have hX : _root_.HlawkaSchatten.DiagonalConstruction.cyclicA p z ≤ Xbar := by
    have hc := hchord (_root_.HlawkaSchatten.DiagonalConstruction.cyclicX z)
    simp_rw [lpNorm_cyclicX hznonneg] at hc
    exact hc.trans (add_le_add (mul_le_mul_of_nonneg_left hX0 hwt)
      (mul_le_mul_of_nonneg_left hX1 ht0))
  have hR : (3 : ℝ) ^ (1 / p) ≤
      (1 - t) * (d.root3Left : ℝ) + t * (d.root3Right : ℝ) := by
    have hc := hchord (fun _ : Fin 3 => (1 : ℝ))
    simp_rw [trialOnesNorm] at hc
    exact hc.trans (add_le_add (mul_le_mul_of_nonneg_left hR0 hwt)
      (mul_le_mul_of_nonneg_left hR1 ht0))
  have hY : Yp ≤ Ybar := by
    have hfactor : 0 ≤ (2 - z) / 3 := by linarith only [hzhi']
    have hm := mul_le_mul_of_nonneg_left hR hfactor
    dsimp [Yp, Ybar, Y0, Y1]
    nlinarith only [hm]
  let A0 := a * (2 - la)
  let A1 := b * (2 - lb)
  let B0 := a * la
  let B1 := b * lb
  have hA0 : 0 < A0 := mul_pos ha (sub_pos.mpr hla.2)
  have hA1 : 0 < A1 := mul_pos (ha.trans hab) (sub_pos.mpr hlb.2)
  have hB0 : 0 < B0 := mul_pos ha hla.1
  have hB1 : 0 < B1 := mul_pos (ha.trans hab) hlb.1
  have hS0 : (curveKnotS j.castSucc : ℝ) ≠ 0 := by
    fin_cases j <;> norm_num [curveKnotS]
  have hS1 : (curveKnotS (curveNext j) : ℝ) ≠ 0 := by
    fin_cases j <;> norm_num [curveKnotS, curveNext]
  have hD : (1 / (curveKnotS (curveNext j) : ℝ) -
      1 / (curveKnotS j.castSucc : ℝ)) ≠ 0 := by
    fin_cases j <;> norm_num [curveKnotS, curveNext]
  let lin (u : ℝ) := u * (curveKnotL j.castSucc : ℝ) +
    ((curveKnotL (curveNext j) : ℝ) - (curveKnotL j.castSucc : ℝ)) *
      (1 - u / (curveKnotS j.castSucc : ℝ)) /
      (1 / (curveKnotS (curveNext j) : ℝ) - 1 / (curveKnotS j.castSucc : ℝ))
  have hscale (u : ℝ) (hu : u ≠ 0) :
      u * reciprocalCurveAffine (curveKnotS j.castSucc : ℝ)
        (curveKnotS (curveNext j) : ℝ) (curveKnotL j.castSucc : ℝ)
        (curveKnotL (curveNext j) : ℝ) (u + 1) = lin u := by
    dsimp [reciprocalCurveAffine, lin]
    rw [add_sub_cancel_right]
    field_simp [hu, hS0, hS1, hD]
    <;> ring
  have hcast (u : ℚ) : (curveValueRat j u : ℝ) =
      reciprocalCurveAffine (curveKnotS j.castSucc : ℝ)
        (curveKnotS (curveNext j) : ℝ) (curveKnotL j.castSucc : ℝ)
        (curveKnotL (curveNext j) : ℝ) ((u : ℝ) + 1) := by
    simp only [curveValueRat, reciprocalCurveAffine, Rat.cast_add, Rat.cast_sub, Rat.cast_mul,
      Rat.cast_div, Rat.cast_one, add_sub_cancel_right]
  have hascale : a * la = lin a := by
    dsimp [la]
    rw [hcast]
    exact hscale a ha.ne'
  have hbscale : b * lb = lin b := by
    dsimp [lb]
    rw [hcast]
    exact hscale b (ha.trans hab).ne'
  have hsplus : s + 1 = p := by dsimp [s]; ring
  have hpscale : s * ell = lin s := by
    dsimp only [ell]
    simpa only [s, sub_add_cancel] using hscale s hs.ne'
  have hB : s * ell = (1 - t) * B0 + t * B1 := by
    dsimp [B0, B1]
    rw [hpscale, hascale, hbscale]
    dsimp [lin, t]
    field_simp [(sub_pos.mpr hab).ne', hS0, hS1, hD]
    <;> ring
  have hA : s * (2 - ell) = (1 - t) * A0 + t * A1 := by
    have hb' := hB
    dsimp only [B0, B1] at hb'
    dsimp only [A0, A1]
    nlinarith only [hb', hst]
  have hAnonneg : 0 ≤ s * (2 - ell) := by rw [hA]; positivity
  have hBnonneg : 0 ≤ s * ell := by rw [hB]; positivity
  let c0 : ℝ := (curveCoefficients j r d 0 : ℝ)
  let c1 : ℝ := (curveCoefficients j r d 1 : ℝ)
  let c2 : ℝ := (curveCoefficients j r d 2 : ℝ)
  have hc0 : 0 < c0 := by dsimp [c0]; exact_mod_cast hcoef 0
  have hc1 : 0 < c1 := by dsimp [c1]; exact_mod_cast hcoef 1
  have hc2 : 0 < c2 := by dsimp [c2]; exact_mod_cast hcoef 2
  have hpoly : 0 < c0 * (1 - t) ^ 2 + 2 * c1 * t * (1 - t) + c2 * t ^ 2 := by
    let c := min c0 (min c1 c2)
    have hc : 0 < c := lt_min hc0 (lt_min hc1 hc2)
    have h0 := mul_le_mul_of_nonneg_right (min_le_left c0 (min c1 c2)) (sq_nonneg (1 - t))
    have h1 := mul_le_mul_of_nonneg_right
      ((min_le_right c0 (min c1 c2)).trans (min_le_left c1 c2))
      (show 0 ≤ 2 * t * (1 - t) by positivity)
    have h2 := mul_le_mul_of_nonneg_right
      ((min_le_right c0 (min c1 c2)).trans (min_le_right c1 c2)) (sq_nonneg t)
    have hsum : c * (1 - t) ^ 2 + c * (2 * t * (1 - t)) + c * t ^ 2 = c := by ring
    change c * (1 - t) ^ 2 ≤ c0 * (1 - t) ^ 2 at h0
    change c * (2 * t * (1 - t)) ≤ c1 * (2 * t * (1 - t)) at h1
    change c * t ^ 2 ≤ c2 * t ^ 2 at h2
    nlinarith only [hc, h0, h1, h2, hsum]
  have hid : 2 * s * (d.zLower : ℝ) - s * (2 - ell) * Xbar - s * ell * Ybar =
      c0 * (1 - t) ^ 2 + 2 * c1 * t * (1 - t) + c2 * t ^ 2 := by
    rw [hA, hB, hst]
    dsimp [c0, c1, c2, Xbar, Ybar, X0, X1, Y0, Y1, A0, A1, B0, B1, la, lb, a, b, z]
    simp [curveCoefficients]
    push_cast
    ring
  have hsurplus : 0 < 2 * s * _root_.HlawkaSchatten.DiagonalConstruction.lpNorm p vz - s * (2 - ell) * _root_.HlawkaSchatten.DiagonalConstruction.cyclicA p z - s * ell * Yp := by
    have h0 := mul_le_mul_of_nonneg_left hZp (show 0 ≤ 2 * s by positivity)
    have h1 := mul_le_mul_of_nonneg_left hX hAnonneg
    have h2 := mul_le_mul_of_nonneg_left hY hBnonneg
    have hpositive : 0 < 2 * s * (d.zLower : ℝ) - s * (2 - ell) * Xbar - s * ell * Ybar := by
      rw [hid]
      exact hpoly
    nlinarith only [h0, h1, h2, hpositive]
  have hcost : s * cyclicCostPerInput p ell z =
      s * (2 - ell) * _root_.HlawkaSchatten.DiagonalConstruction.cyclicA p z + s * ell * Yp - 2 * s * _root_.HlawkaSchatten.DiagonalConstruction.lpNorm p vz := by
    rw [cyclicCostPerInput, trialPairNorm hp0]
    dsimp [Yp, vz]
    ring
  change cyclicCostPerInput p ell z < 0
  by_contra hn
  have hnonneg : 0 ≤ cyclicCostPerInput p ell z := le_of_not_gt hn
  have hm := mul_nonneg hs.le hnonneg
  linarith only [hcost, hsurplus, hm]
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent
