-- Prove2me | solution 1 for HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.centeredEntropyNorm_hasDerivAt_line
-- status  : ACCEPTED   (prove)
-- author  : @savarin
-- created : 2026-12-17T22:25:57.54705+00:00
-- url     : https://prove2.me/submissions/deb714cc-ae42-4c36-806e-44747c6c04a2

import Definitions.hex_2d.hex_20.Def_HlawkaDiagonal_v1_Data_FinalSupport_AboveExponent_Calculus_EntropyValues
import Definitions.hex_f1.hex_24.Def_HlawkaSchatten_DiagonalConstruction_Basic
import Definitions.hex_da.hex_a2.Def_HlawkaSchatten_DiagonalConstruction_NormHessian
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
import Theorems.hex_10.hex_c9.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_Geometry_normSlope_eq_unitGradient
import Theorems.hex_a9.hex_45.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_normalizedPowerMass_probability
import Theorems.hex_24.hex_3a.Thm_HlawkaDiagonal_v1_HlawkaSchatten_DiagonalConstruction_hasDerivAt_lpNorm_line
import Theorems.hex_ad.hex_25.Thm_HlawkaDiagonal_v1_HlawkaSchatten_DiagonalConstruction_lpNorm_pos
import Theorems.hex_a8.hex_26.Thm_HlawkaSchatten_powerGradient_mul_self
namespace HlawkaDiagonal_v1.HlawkaSchatten
end HlawkaDiagonal_v1.HlawkaSchatten
namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Geometry
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Geometry
namespace HlawkaDiagonal_v1.HlawkaSchatten.DiagonalConstruction
end HlawkaDiagonal_v1.HlawkaSchatten.DiagonalConstruction
set_option autoImplicit false
open scoped BigOperators Topology ContDiff

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction Geometry Filter
open scoped Topology
private theorem log_abs_power {p : ℝ} (hp : 0 < p) (y : ℝ) :
    Real.log (|y| ^ p) = p * Real.log |y| := by
  by_cases hy : y = 0
  · simp [hy, hp.ne']
  · exact Real.log_rpow (abs_pos.mpr hy) p
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction Geometry Filter
open scoped Topology
private theorem entropy_power_atom {p : ℝ} (hp : 0 < p) (y : ℝ) :
    Real.negMulLog (|y| ^ p) = -p * (|y| ^ p * Real.log |y|) := by
  rw [Real.negMulLog, log_abs_power hp]
  ring
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction Geometry Filter
open scoped Topology
private theorem entropy_mass_identity {p : ℝ} (hp : 0 < p) (x : Fin 3 → ℝ) :
    threeEntropy (normalizedPowerMass p x) =
      -p * ∑ i, |x i / _root_.HlawkaSchatten.DiagonalConstruction.lpNorm p x| ^ p * Real.log |x i / _root_.HlawkaSchatten.DiagonalConstruction.lpNorm p x| := by
  dsimp only [threeEntropy, normalizedPowerMass]
  simp_rw [entropy_power_atom hp]
  rw [Finset.mul_sum]
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction Geometry Filter
open scoped Topology
private theorem entropy_powerGradient_self {p : ℝ} (hp : 0 < p) (y : ℝ) :
    _root_.HlawkaSchatten.powerGradient p y * y = |y| ^ p := by
  rw [_root_.HlawkaSchatten.powerGradient_mul_self hp]
  dsimp only [_root_.HlawkaSchatten.powerPotential]
  field_simp [hp.ne']
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction Geometry Filter
open scoped Topology
private theorem powerLog_hasDerivAt {p : ℝ} (hp : 2 < p) (y : ℝ) :
    HasDerivAt (fun u : ℝ => |u| ^ p * Real.log |u|)
      ((p * Real.log |y| + 1) * _root_.HlawkaSchatten.powerGradient p y) y := by
  have hp0 : 0 < p := by linarith only [hp]
  by_cases hy : y = 0
  · subst y
    have habs : Tendsto (fun u : ℝ => |u|) (𝓝[≠] 0) (𝓝[>] 0) := by
      apply tendsto_nhdsWithin_iff.mpr
      constructor
      · have hc : Tendsto (fun u : ℝ => |u|) (𝓝 (0 : ℝ)) (𝓝 |(0 : ℝ)|) :=
          (continuous_abs : Continuous (fun u : ℝ => |u|)).continuousAt.tendsto
        simpa only [abs_zero] using hc.mono_left
          (nhdsWithin_le_nhds : 𝓝[≠] (0 : ℝ) ≤ 𝓝 (0 : ℝ))
      · filter_upwards [self_mem_nhdsWithin] with u hu
        exact abs_pos.mpr hu
    have hl := (tendsto_log_mul_rpow_nhdsGT_zero
      (show 0 < p - 1 by linarith only [hp])).comp habs
    have hg : (p * Real.log |(0 : ℝ)| + 1) * _root_.HlawkaSchatten.powerGradient p 0 = 0 := by
      simp [_root_.HlawkaSchatten.powerGradient]
    rw [hg]
    apply hasDerivAt_iff_tendsto_slope_zero.mpr
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    have hl' : Tendsto (fun u : ℝ => |Real.log |u| * |u| ^ (p - 1)|)
        (𝓝[≠] (0 : ℝ)) (𝓝 (0 : ℝ)) := by
      simpa only [Function.comp_apply, abs_zero] using hl.abs
    apply hl'.congr'
    filter_upwards [self_mem_nhdsWithin] with u hu
    have hu0 : u ≠ 0 := hu
    have hau : 0 < |u| := abs_pos.mpr hu0
    simp only [zero_add, abs_zero, Real.log_zero, mul_zero, sub_zero, smul_eq_mul,
      Real.norm_eq_abs, abs_mul, abs_inv, abs_abs,
      abs_of_nonneg (Real.rpow_nonneg (abs_nonneg u) p),
      abs_of_nonneg (Real.rpow_nonneg (abs_nonneg u) (p - 1))]
    rw [Real.rpow_sub hau p 1, Real.rpow_one]
    ring
  · have ha : |y| ≠ 0 := abs_ne_zero.mpr hy
    have hsign : (SignType.sign y : ℝ) * y = |y| := by
      rcases lt_or_gt_of_ne hy with h | h
      · simp [h, abs_of_neg h]
      · simp [h, abs_of_pos h]
    have hquot : (SignType.sign y : ℝ) / |y| = 1 / y := by
      apply (div_eq_div_iff ha hy).mpr
      simpa only [one_mul] using hsign
    have hcancel : |y| ^ p * ((SignType.sign y : ℝ) / |y|) = _root_.HlawkaSchatten.powerGradient p y := by
      rw [hquot]
      rw [mul_one_div]
      exact (div_eq_iff hy).mpr (entropy_powerGradient_self hp0 y).symm
    have hh := (hasDerivAt_abs_rpow y (by linarith : 1 < p)).mul
      ((hasDerivAt_abs hy).log ha)
    convert! hh using 1
    rw [hcancel]
    dsimp only [_root_.HlawkaSchatten.powerGradient]
    ring
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction Geometry Filter
open scoped Topology
/-- The line derivative retains all zero coordinates of the nonzero vector. -/
theorem _root_.solution {p : ℝ}
    (hp : p ∈ Set.Icc (27 / 10 : ℝ) (17 / 4)) {x : Fin 3 → ℝ} (hx : x ≠ 0)
    (v : Fin 3 → ℝ) :
    HasDerivAt (fun t : ℝ => centeredEntropyNorm p (x + t • v))
      (∑ i, centeredEntropyGradient p x i * v i) 0 := by
  have hp2 : 2 < p := by have h := hp.1; norm_num at h ⊢; linarith only [h]
  have hp1 : 1 < p := by linarith only [hp2]
  have hp0 : 0 < p := by linarith only [hp2]
  let N := _root_.HlawkaSchatten.DiagonalConstruction.lpNorm p x
  let U (i : Fin 3) := x i / N
  let G (i : Fin 3) := _root_.HlawkaSchatten.powerGradient p (U i)
  let q (i : Fin 3) := p * Real.log |U i| + 1
  let H := threeEntropy (normalizedPowerMass p x)
  let D := _root_.HlawkaSchatten.DiagonalConstruction.normSlope p x v
  let Q := ∑ i, q i * G i * v i
  let E := ∑ i, q i * G i * ((v i * N - x i * D) / N ^ 2)
  have hNpos : 0 < N := lpNorm_pos hp0 hx
  have hD : D = ∑ i, G i * v i := normSlope_eq_unitGradient hp2 x v hNpos
  have hN : HasDerivAt (fun t : ℝ => _root_.HlawkaSchatten.DiagonalConstruction.lpNorm p (x + t • v)) D 0 := by
    simpa only [zero_smul, add_zero, D] using
      hasDerivAt_lpNorm_line hp1 x v 0 (by simpa only [zero_smul, add_zero] using hx)
  have hU (i : Fin 3) : HasDerivAt
      (fun t : ℝ => (x i + t * v i) / _root_.HlawkaSchatten.DiagonalConstruction.lpNorm p (x + t • v))
      ((v i * N - x i * D) / N ^ 2) 0 := by
    convert! (((hasDerivAt_id (0 : ℝ)).mul_const (v i)).const_add (x i)).div hN
      (by simpa only [zero_smul, add_zero, N] using hNpos.ne')
      using 1 <;> simp [N, id_eq]
  have hPhi (i : Fin 3) : HasDerivAt
      (fun t : ℝ => |(x i + t * v i) / _root_.HlawkaSchatten.DiagonalConstruction.lpNorm p (x + t • v)| ^ p *
        Real.log |(x i + t * v i) / _root_.HlawkaSchatten.DiagonalConstruction.lpNorm p (x + t • v)|)
      (q i * G i * ((v i * N - x i * D) / N ^ 2)) 0 := by
    convert! (powerLog_hasDerivAt hp2
      ((x i + 0 * v i) / _root_.HlawkaSchatten.DiagonalConstruction.lpNorm p (x + 0 • v))).comp 0 (hU i) using 1 <;>
      simp [Function.comp_def, U, N, G, q]
  have hSum := HasDerivAt.fun_sum (u := Finset.univ) (fun i _ => hPhi i)
  have hraw := hN.mul ((hSum.const_mul (-p)).sub_const (11 / 20 : ℝ))
  have hfunc : (fun t : ℝ => _root_.HlawkaSchatten.DiagonalConstruction.lpNorm p (x + t • v) *
      ((-p) * (∑ i, |(x i + t * v i) / _root_.HlawkaSchatten.DiagonalConstruction.lpNorm p (x + t • v)| ^ p *
        Real.log |(x i + t * v i) / _root_.HlawkaSchatten.DiagonalConstruction.lpNorm p (x + t • v)|) - 11 / 20)) =
      (fun t : ℝ => centeredEntropyNorm p (x + t • v)) := by
    funext t
    rw [centeredEntropyNorm, entropy_mass_identity hp0]
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  change HasDerivAt (fun t : ℝ => _root_.HlawkaSchatten.DiagonalConstruction.lpNorm p (x + t • v) *
      ((-p) * (∑ i, |(x i + t * v i) / _root_.HlawkaSchatten.DiagonalConstruction.lpNorm p (x + t • v)| ^ p *
        Real.log |(x i + t * v i) / _root_.HlawkaSchatten.DiagonalConstruction.lpNorm p (x + t • v)|) - 11 / 20)) _ 0 at hraw
  rw [hfunc] at hraw
  have hH : H = -p * ∑ i, |U i| ^ p * Real.log |U i| := entropy_mass_identity hp0 x
  have hmass : ∑ i, |U i| ^ p = 1 := (normalizedPowerMass_probability hp0 hx).2
  have hself : ∑ i, q i * G i * U i = 1 - H := by
    have hi (i : Fin 3) : q i * G i * U i =
        p * (|U i| ^ p * Real.log |U i|) + |U i| ^ p := by
      rw [mul_assoc, entropy_powerGradient_self hp0 (U i)]
      dsimp only [q]
      ring
    simp_rw [hi]
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, hmass]
    linarith only [hH]
  have hE : N * E = Q - D * (1 - H) := by
    dsimp only [E, Q]
    rw [Finset.mul_sum, ← hself, Finset.mul_sum, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i _
    dsimp only [U]
    field_simp [hNpos.ne']
  have hpair : ∑ i, centeredEntropyGradient p x i * v i =
      -p * Q + (p + (1 - p) * H - 11 / 20) * D := by
    have hi (i : Fin 3) : centeredEntropyGradient p x i * v i =
        -p * (q i * G i * v i) + (p + (1 - p) * H - 11 / 20) * (G i * v i) := by
      change (p * G i * (-Real.log (|U i| ^ p) - H + (H - 11 / 20) / p)) * v i = _
      rw [log_abs_power hp0]
      dsimp only [q]
      field_simp [hp0.ne']
      ring
    simp_rw [hi]
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ← hD]
  have hslope : D * ((-p) * (∑ i, |U i| ^ p * Real.log |U i|) - 11 / 20) + N * ((-p) * E) =
      -p * Q + (p + (1 - p) * H - 11 / 20) * D := by
    rw [← hH]
    calc
      _ = D * (H - 11 / 20) - p * (N * E) := by ring
      _ = _ := by rw [hE]; ring
  convert! hraw using 1
  simpa only [zero_smul, add_zero, zero_mul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    N, U, E] using (hpair.trans hslope.symm)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent
