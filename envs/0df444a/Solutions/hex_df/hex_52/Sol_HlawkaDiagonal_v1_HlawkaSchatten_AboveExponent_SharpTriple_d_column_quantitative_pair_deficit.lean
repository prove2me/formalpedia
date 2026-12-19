-- Prove2me | solution 1 for HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.SharpTriple.d_column_quantitative_pair_deficit
-- status  : ACCEPTED   (prove)
-- author  : @savarin
-- created : 2026-12-18T04:17:20.800851+00:00
-- url     : https://prove2.me/submissions/600a0f93-cab2-451b-993e-3e335e648998

import Definitions.hex_bb.hex_1b.Def_HlawkaDiagonal_v1_Data_AboveExponent_Foundation_CriticalExponent
import Definitions.hex_7f.hex_b3.Def_HlawkaDiagonal_v1_Data_AboveExponent_Geometry_Projection
import Definitions.hex_bf.hex_2f.Def_HlawkaDiagonal_v1_Data_AboveExponent_Geometry_Stationarity
import Definitions.hex_08.hex_33.Def_HlawkaDiagonal_v1_Data_AboveExponent_Reduction_SharpData
import Definitions.hex_6c.hex_44.Def_HlawkaDiagonal_v1_Data_AboveExponent_Reduction_SharpReciprocal
import Definitions.hex_da.hex_2b.Def_HlawkaDiagonal_v1_Data_FinalSupport_AboveExponent_Geometry_ColumnClassification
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
import Theorems.hex_92.hex_cf.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_SharpTriple_d_column_angular_budget
import Theorems.hex_62.hex_ec.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_SharpTriple_d_column_charged_ratios_lt_one
import Theorems.hex_4f.hex_45.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_SharpTriple_d_column_dominance
import Theorems.hex_f6.hex_be.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_SharpTriple_d_column_length_equations
import Theorems.hex_e2.hex_fb.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_sharpReciprocal_pos_and_lt_one
import Theorems.hex_c5.hex_26.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_two_lt_criticalExponent
import Theorems.hex_6b.hex_21.Thm_HlawkaDiagonal_v1_HlawkaSchatten_DiagonalConstruction_normalized_power_deficit_le
namespace HlawkaDiagonal_v1.HlawkaSchatten
end HlawkaDiagonal_v1.HlawkaSchatten
namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Geometry
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Geometry
namespace HlawkaDiagonal_v1.HlawkaSchatten.DiagonalConstruction
end HlawkaDiagonal_v1.HlawkaSchatten.DiagonalConstruction
set_option autoImplicit false
open scoped BigOperators Topology ContDiff

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction Geometry
private theorem sum_cyclic (f : Fin 3 → ℝ) (i : Fin 3) :
    ∑ r, f r = f i + f (projectionNext i) + f (projectionPrev i) := by
  fin_cases i <;> simp [Fin.sum_univ_three, projectionNext, projectionPrev] <;> ring
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction Geometry
private theorem two_term_holder {s c a T R : ℝ} (hs : 1 < s)
    (hc : 0 < c) (ha : 0 < a) (hT : 0 ≤ T) (hR : 0 ≤ R) :
    (c * T + a * R) ^ s /
      (c ^ (s / (s - 1)) + a ^ (s / (s - 1))) ^ (s - 1) ≤ T ^ s + R ^ s := by
  let r := s / (s - 1)
  have hs0 : 0 < s := zero_lt_one.trans hs
  have hr : 0 < r := div_pos hs0 (sub_pos.mpr hs)
  have hconj : s.HolderConjugate r := .conjExponent hs
  have hh := Real.inner_le_Lp_mul_Lq Finset.univ (![c, a] : Fin 2 → ℝ)
    (![T, R] : Fin 2 → ℝ) hconj.symm
  have hh' : c * T + a * R ≤
      (c ^ r + a ^ r) ^ (1 / r) * (T ^ s + R ^ s) ^ (1 / s) := by
    simpa only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.head_cons, Matrix.tail_cons, Real.norm_eq_abs,
      abs_of_pos hc, abs_of_pos ha, abs_of_nonneg hT, abs_of_nonneg hR] using hh
  have hC : 0 < c ^ r + a ^ r := add_pos (Real.rpow_pos_of_pos hc r) (Real.rpow_pos_of_pos ha r)
  have hTR : 0 ≤ T ^ s + R ^ s := add_nonneg (Real.rpow_nonneg hT s) (Real.rpow_nonneg hR s)
  have hCR : 0 ≤ c * T + a * R := add_nonneg (mul_nonneg hc.le hT) (mul_nonneg ha.le hR)
  have hp := Real.rpow_le_rpow hCR hh' hs0.le
  rw [Real.mul_rpow (Real.rpow_nonneg hC.le _) (Real.rpow_nonneg hTR _),
    ← Real.rpow_mul hC.le, ← Real.rpow_mul hTR] at hp
  have he : (1 / r) * s = s - 1 := by dsimp only [r]; field_simp [hs0.ne', (sub_pos.mpr hs).ne']
  rw [he, one_div_mul_cancel hs0.ne', Real.rpow_one] at hp
  have hd : 0 < (c ^ r + a ^ r) ^ (s - 1) := Real.rpow_pos_of_pos hC _
  apply (div_le_iff₀ hd).mpr
  nlinarith only [hp]
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction Geometry
private theorem budget_deficit {s c a b m P R T V U : ℝ} (hs : 1 < s)
    (hc : 0 < c) (ha : 0 < a) (hb : 0 ≤ b) (hm : 0 ≤ m)
    (hR : 0 ≤ R) (hT : 0 ≤ T) (hV : V ∈ Set.Icc (0 : ℝ) 1) (hU : U ∈ Set.Icc (0 : ℝ) 1)
    (hbudget : R ^ s + T ^ s + V ^ s + U ^ s = 2)
    (hP1 : P = c * T + a * R) (hP2 : P = b * V + m * U) :
    min b m * (P ^ s / (c ^ (s / (s - 1)) + a ^ (s / (s - 1))) ^ (s - 1)) / s ≤
      b + m - P := by
  let J := P ^ s / (c ^ (s / (s - 1)) + a ^ (s / (s - 1))) ^ (s - 1)
  have hJ : J ≤ T ^ s + R ^ s := by dsimp only [J]; rw [hP1]; exact two_term_holder hs hc ha hT hR
  have hv := normalized_power_deficit_le hs (by norm_num : (0 : ℝ) ≤ 1) hV.1 hV.2
  have hu := normalized_power_deficit_le hs (by norm_num : (0 : ℝ) ≤ 1) hU.1 hU.2
  simp only [Real.one_rpow, div_one] at hv hu
  have hratio : J / s ≤ (1 - V) + (1 - U) := by
    apply (div_le_iff₀ (zero_lt_one.trans hs)).mpr
    nlinarith only [hJ, hbudget, hv, hu]
  have hmin : 0 ≤ min b m := le_min hb hm
  have hmul := mul_le_mul_of_nonneg_left hratio hmin
  have hv' := mul_le_mul_of_nonneg_right (min_le_left b m) (sub_nonneg.mpr hV.2)
  have hu' := mul_le_mul_of_nonneg_right (min_le_right b m) (sub_nonneg.mpr hU.2)
  change min b m * J / s ≤ b + m - P
  calc
    _ = min b m * (J / s) := by ring
    _ ≤ min b m * ((1 - V) + (1 - U)) := hmul
    _ ≤ b * (1 - V) + m * (1 - U) := by nlinarith only [hv', hu']
    _ = _ := by rw [hP2]; ring
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction Geometry
/-- The original quantitative pair deficit holds on every actual negative column. -/
theorem _root_.solution {p : ℝ} (hp : criticalExponent < p)
    (Y : SharpTriple p) (i k : Fin 3) (hw : 0 < stationarityTotal Y.inputs k)
    (hD : Y.IsDColumn i k) :
    let s := p - 1
    let alpha := (2 - sharpReciprocal p) ^ (1 / s)
    let eta := sharpReciprocal p ^ (1 / s)
    let c := alpha / eta
    let P := alpha * _root_.HlawkaSchatten.DiagonalConstruction.lpNorm p (stationarityPair Y.inputs i)
    min (_root_.HlawkaSchatten.DiagonalConstruction.lpNorm p (Y.inputs (projectionNext i))) (_root_.HlawkaSchatten.DiagonalConstruction.lpNorm p (Y.inputs (projectionPrev i))) *
        (P ^ s / (c ^ (s / (s - 1)) + _root_.HlawkaSchatten.DiagonalConstruction.lpNorm p (Y.inputs i) ^ (s / (s - 1))) ^ (s - 1)) / s ≤
      _root_.HlawkaSchatten.DiagonalConstruction.lpNorm p (Y.inputs (projectionNext i)) + _root_.HlawkaSchatten.DiagonalConstruction.lpNorm p (Y.inputs (projectionPrev i)) - P := by
  dsimp only
  let s := p - 1
  let l := sharpReciprocal p
  let A := 2 - l
  let alpha := A ^ (1 / s)
  let eta := l ^ (1 / s)
  let c := alpha / eta
  let a := _root_.HlawkaSchatten.DiagonalConstruction.lpNorm p (Y.inputs i)
  let b := _root_.HlawkaSchatten.DiagonalConstruction.lpNorm p (Y.inputs (projectionNext i))
  let m := _root_.HlawkaSchatten.DiagonalConstruction.lpNorm p (Y.inputs (projectionPrev i))
  let d := Y.pairUnit i k
  let P := alpha * _root_.HlawkaSchatten.DiagonalConstruction.lpNorm p (stationarityPair Y.inputs i)
  let R := alpha * |Y.inputUnit i k| / d
  let T := eta * stationarityTotal Y.inputs k / d
  let V := alpha * |Y.inputUnit (projectionNext i) k| / d
  let U := alpha * |Y.inputUnit (projectionPrev i) k| / d
  have hs : 1 < s := by dsimp only [s]; linarith only [two_lt_criticalExponent.trans hp]
  have hs0 : 0 < s := zero_lt_one.trans hs
  have hl : 0 < l := (sharpReciprocal_pos_and_lt_one hp).1
  have hA : 0 < A := by dsimp only [A]; linarith only [(sharpReciprocal_pos_and_lt_one hp).2]
  have halpha : 0 < alpha := Real.rpow_pos_of_pos hA _
  have heta : 0 < eta := Real.rpow_pos_of_pos hl _
  have hc : 0 < c := div_pos halpha heta
  have hd : 0 < d := (Y.d_column_dominance hp i k hw hD).1
  have ha : 0 < a := Y.input_pos i
  have hb : 0 ≤ b := (Y.input_pos _).le
  have hm : 0 ≤ m := (Y.input_pos _).le
  have hrootA : alpha ^ s = A := by
    dsimp only [alpha]
    rw [← Real.rpow_mul hA.le, one_div_mul_cancel hs0.ne', Real.rpow_one]
  have hrootl : eta ^ s = l := by
    dsimp only [eta]
    rw [← Real.rpow_mul hl.le, one_div_mul_cancel hs0.ne', Real.rpow_one]
  have hcharge (j : Fin 3) : (alpha * |Y.inputUnit j k| / d) ^ s =
      A * (|Y.inputUnit j k| / d) ^ s := by
    rw [show alpha * |Y.inputUnit j k| / d = alpha * (|Y.inputUnit j k| / d) by ring,
      Real.mul_rpow halpha.le (div_nonneg (abs_nonneg _) hd.le), hrootA]
  have htotalCharge : T ^ s = l * (stationarityTotal Y.inputs k / d) ^ s := by
    dsimp only [T]
    rw [show eta * stationarityTotal Y.inputs k / d = eta * (stationarityTotal Y.inputs k / d) by ring,
      Real.mul_rpow heta.le (div_nonneg hw.le hd.le), hrootl]
  have hbudget : R ^ s + T ^ s + V ^ s + U ^ s = 2 := by
    dsimp only [R, V, U]
    rw [hcharge, htotalCharge, hcharge, hcharge]
    have hh := Y.d_column_angular_budget hp i k hw hD
    rw [sum_cyclic (fun j => (|Y.inputUnit j k| / d) ^ s) i] at hh
    change l * (stationarityTotal Y.inputs k / d) ^ s +
      A * ((|Y.inputUnit i k| / d) ^ s + (|Y.inputUnit (projectionNext i) k| / d) ^ s +
        (|Y.inputUnit (projectionPrev i) k| / d) ^ s) = 2 at hh
    nlinarith only [hh]
  have hnn (j : Fin 3) : 0 ≤ alpha * |Y.inputUnit j k| / d :=
    div_nonneg (mul_nonneg halpha.le (abs_nonneg _)) hd.le
  have hsmall (j : Fin 3) : alpha * |Y.inputUnit j k| / d < 1 := by
    have hh := (Y.d_column_charged_ratios_lt_one hp i k hw hD).2 j
    apply (Real.rpow_lt_rpow_iff (hnn j) zero_le_one hs0).mp
    rw [Real.one_rpow, hcharge]
    exact hh
  have hP1 : P = c * T + a * R := by
    have hh := (Y.d_column_length_equations hp i k hw hD).1
    change _root_.HlawkaSchatten.DiagonalConstruction.lpNorm p (stationarityPair Y.inputs i) = stationarityTotal Y.inputs k / d +
      _root_.HlawkaSchatten.DiagonalConstruction.lpNorm p (Y.inputs i) * (|Y.inputUnit i k| / d) at hh
    dsimp only [P, c, T, a, R]
    rw [hh]
    field_simp [heta.ne', hd.ne']
    <;> ring
  have hP2 : P = b * V + m * U := by
    have hh := (Y.d_column_length_equations hp i k hw hD).2
    dsimp only [P, b, m, V, U]
    rw [hh]
    ring
  exact budget_deficit hs hc ha hb hm (hnn i)
    (div_nonneg (mul_nonneg heta.le hw.le) hd.le)
    ⟨hnn _, (hsmall _).le⟩ ⟨hnn _, (hsmall _).le⟩ hbudget hP1 hP2
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent
