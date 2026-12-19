-- Prove2me | solution 1 for HlawkaDiagonal_v1.HlawkaSchatten.DiagonalConstruction.normalized_pair_sum_le
-- status  : ACCEPTED   (prove)
-- author  : @savarin
-- created : 2026-12-17T22:13:44.417998+00:00
-- url     : https://prove2.me/submissions/d3a7786b-d0e1-480b-a8c2-d15354577cd3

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
import Theorems.hex_e5.hex_16.Thm_HlawkaDiagonal_v1_HlawkaSchatten_DiagonalConstruction_lpNorm_nonneg
import Theorems.hex_ad.hex_25.Thm_HlawkaDiagonal_v1_HlawkaSchatten_DiagonalConstruction_lpNorm_pos
import Theorems.hex_7c.hex_d6.Thm_HlawkaDiagonal_v1_HlawkaSchatten_DiagonalConstruction_weighted_abs_rpow_div
import Theorems.hex_ee.hex_f6.Thm_HlawkaSchatten_DiagonalConstruction_weighted_lp_power
import Theorems.hex_89.hex_4e.Thm_HlawkaSchatten_convexOn_abs_rpow
set_option autoImplicit false
open scoped BigOperators Topology ContDiff

namespace HlawkaDiagonal_v1.HlawkaSchatten.DiagonalConstruction
variable {ι : Type*} [Fintype ι]
/-- Jensen's inequality for the weighted mean of `p`-th powers. -/
private theorem weighted_mean_power_le {p : ℝ} (hp : 1 < p) (a b : ι → ℝ)
    (ha : ∀ i, 0 < a i) (hb : ∀ i, 0 ≤ b i) (hs : ∑ i, a i = 2) :
    ((∑ i, b i) / 2) ^ p ≤ (∑ i, b i ^ p / a i ^ (p - 1)) / 2 := by
  have h := (_root_.HlawkaSchatten.convexOn_abs_rpow hp.le).map_sum_le (t := Finset.univ)
    (w := fun i ↦ a i / 2) (p := fun i ↦ b i / a i)
    (fun i _ ↦ div_nonneg (ha i).le (by norm_num))
    (by rw [← Finset.sum_div, hs]; norm_num) (fun _ _ ↦ Set.mem_univ _)
  simp only [smul_eq_mul] at h
  have hmean (i : ι) : a i / 2 * (b i / a i) = b i / 2 := by
    field_simp [(ha i).ne']
  have hpower (i : ι) : a i / 2 * |b i / a i| ^ p =
      (b i ^ p / a i ^ (p - 1)) / 2 := by
    calc
      _ = (a i * |b i / a i| ^ p) / 2 := by ring
      _ = _ := by rw [weighted_abs_rpow_div (ha i), abs_of_nonneg (hb i)]
  have habs : |(∑ i, b i) / 2| = (∑ i, b i) / 2 :=
    abs_of_nonneg (div_nonneg (Finset.sum_nonneg fun i _ ↦ hb i) (by norm_num))
  simpa only [hmean, hpower, ← Finset.sum_div, habs] using h
end HlawkaDiagonal_v1.HlawkaSchatten.DiagonalConstruction

namespace HlawkaDiagonal_v1.HlawkaSchatten.DiagonalConstruction
variable {ι : Type*} [Fintype ι]
/-- The full total-norm-dependent envelope before dividing by the pair gap. -/
theorem _root_.solution {p : ℝ} (hp : 1 < p) (x y z : ι → ℝ)
    (hx : x ≠ 0) (hy : y ≠ 0) (hz : z ≠ 0)
    (hS : _root_.HlawkaSchatten.DiagonalConstruction.lpNorm p x + _root_.HlawkaSchatten.DiagonalConstruction.lpNorm p y + _root_.HlawkaSchatten.DiagonalConstruction.lpNorm p z = 1) :
    _root_.HlawkaSchatten.DiagonalConstruction.lpNorm p (x + y) + _root_.HlawkaSchatten.DiagonalConstruction.lpNorm p (x + z) + _root_.HlawkaSchatten.DiagonalConstruction.lpNorm p (y + z) ≤
      2 * scalarEnvelopeRoot p (_root_.HlawkaSchatten.DiagonalConstruction.lpNorm p (x + y + z)) := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  let a : Fin 3 → ℝ := ![_root_.HlawkaSchatten.DiagonalConstruction.lpNorm p x + _root_.HlawkaSchatten.DiagonalConstruction.lpNorm p y,
    _root_.HlawkaSchatten.DiagonalConstruction.lpNorm p x + _root_.HlawkaSchatten.DiagonalConstruction.lpNorm p z, _root_.HlawkaSchatten.DiagonalConstruction.lpNorm p y + _root_.HlawkaSchatten.DiagonalConstruction.lpNorm p z]
  let b : Fin 3 → ℝ := ![_root_.HlawkaSchatten.DiagonalConstruction.lpNorm p (x + y), _root_.HlawkaSchatten.DiagonalConstruction.lpNorm p (x + z), _root_.HlawkaSchatten.DiagonalConstruction.lpNorm p (y + z)]
  have ha : ∀ i, 0 < a i := by
    intro i
    fin_cases i
    · exact add_pos (lpNorm_pos hp0 hx) (lpNorm_pos hp0 hy)
    · exact add_pos (lpNorm_pos hp0 hx) (lpNorm_pos hp0 hz)
    · exact add_pos (lpNorm_pos hp0 hy) (lpNorm_pos hp0 hz)
  have hb : ∀ i, 0 ≤ b i := by
    intro i
    fin_cases i <;> exact lpNorm_nonneg p _
  have hsum : ∑ i, a i = 2 := by
    simp only [a, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
    linarith
  have hmean := weighted_mean_power_le hp a b ha hb hsum
  have hweighted := _root_.HlawkaSchatten.DiagonalConstruction.weighted_lp_power hp x y z
  rw [hS, Real.one_rpow, div_one] at hweighted
  simp only [a, b, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] at hmean
  have hpow : ((_root_.HlawkaSchatten.DiagonalConstruction.lpNorm p (x + y) + _root_.HlawkaSchatten.DiagonalConstruction.lpNorm p (x + z) + _root_.HlawkaSchatten.DiagonalConstruction.lpNorm p (y + z)) / 2) ^ p ≤
      (1 + _root_.HlawkaSchatten.DiagonalConstruction.lpNorm p (x + y + z) ^ p) / 2 := by linarith
  have hbase : 0 ≤ (1 + _root_.HlawkaSchatten.DiagonalConstruction.lpNorm p (x + y + z) ^ p) / 2 :=
    div_nonneg (add_nonneg zero_le_one
      (Real.rpow_nonneg (lpNorm_nonneg p (x + y + z)) p)) (by norm_num)
  have hroot : scalarEnvelopeRoot p (_root_.HlawkaSchatten.DiagonalConstruction.lpNorm p (x + y + z)) ^ p =
      (1 + _root_.HlawkaSchatten.DiagonalConstruction.lpNorm p (x + y + z) ^ p) / 2 := by
    rw [scalarEnvelopeRoot, ← Real.rpow_mul hbase,
      one_div_mul_cancel hp0.ne', Real.rpow_one]
  rw [← hroot] at hpow
  have h := (Real.rpow_le_rpow_iff
    (div_nonneg (add_nonneg (add_nonneg (lpNorm_nonneg p (x + y))
      (lpNorm_nonneg p (x + z))) (lpNorm_nonneg p (y + z))) (by norm_num))
    (Real.rpow_nonneg hbase _) hp0).mp hpow
  change (_root_.HlawkaSchatten.DiagonalConstruction.lpNorm p (x + y) + _root_.HlawkaSchatten.DiagonalConstruction.lpNorm p (x + z) + _root_.HlawkaSchatten.DiagonalConstruction.lpNorm p (y + z)) / 2 ≤
    scalarEnvelopeRoot p (_root_.HlawkaSchatten.DiagonalConstruction.lpNorm p (x + y + z)) at h
  linarith
end HlawkaDiagonal_v1.HlawkaSchatten.DiagonalConstruction
