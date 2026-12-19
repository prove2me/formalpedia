-- Prove2me | solution 1 for HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.SharpTriple.t_column_nonlabel_pair_lt_total
-- status  : ACCEPTED   (prove)
-- author  : @savarin
-- created : 2026-12-17T23:37:58.373686+00:00
-- url     : https://prove2.me/submissions/4b077636-6265-4db2-a5bb-a1872753ecfc

import Definitions.hex_bb.hex_1b.Def_HlawkaDiagonal_v1_Data_AboveExponent_Foundation_CriticalExponent
import Definitions.hex_7f.hex_b3.Def_HlawkaDiagonal_v1_Data_AboveExponent_Geometry_Projection
import Definitions.hex_bf.hex_2f.Def_HlawkaDiagonal_v1_Data_AboveExponent_Geometry_Stationarity
import Definitions.hex_08.hex_33.Def_HlawkaDiagonal_v1_Data_AboveExponent_Reduction_SharpData
import Definitions.hex_6c.hex_44.Def_HlawkaDiagonal_v1_Data_AboveExponent_Reduction_SharpReciprocal
import Definitions.hex_da.hex_2b.Def_HlawkaDiagonal_v1_Data_FinalSupport_AboveExponent_Geometry_ColumnClassification
import Definitions.hex_f1.hex_24.Def_HlawkaSchatten_DiagonalConstruction_Basic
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
import Theorems.hex_0e.hex_a3.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_SharpTriple_stationarity
import Theorems.hex_e2.hex_fb.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_sharpReciprocal_pos_and_lt_one
import Theorems.hex_c5.hex_26.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_two_lt_criticalExponent
import Theorems.hex_cd.hex_87.Thm_HlawkaDiagonal_v1_HlawkaSchatten_DiagonalConstruction_lpNorm_add
import Theorems.hex_80.hex_98.Thm_HlawkaDiagonal_v1_HlawkaSchatten_strictMono_signedPower
import Theorems.hex_92.hex_ff.Thm_HlawkaSchatten_powerGradient_eq_signedPower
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
private theorem index_cases (i j : Fin 3) :
    j = i ∨ j = projectionNext i ∨ j = projectionPrev i := by
  fin_cases i <;> fin_cases j <;> decide
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction Geometry
private theorem sum_cyclic (f : Fin 3 → ℝ) (i : Fin 3) :
    ∑ r, f r = f i + f (projectionNext i) + f (projectionPrev i) := by
  fin_cases i <;> simp [Fin.sum_univ_three, projectionNext, projectionPrev] <;> ring
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction Geometry
private theorem pair_entries {p : ℝ} (Y : SharpTriple p) (i m : Fin 3) :
    stationarityPair Y.inputs i m =
      Y.inputs (projectionNext i) m + Y.inputs (projectionPrev i) m := by
  change stationarityTotal Y.inputs m - Y.inputs i m = _
  have ht : stationarityTotal Y.inputs m = ∑ r, Y.inputs r m := by
    simp only [stationarityTotal, Finset.sum_apply]
  rw [ht, sum_cyclic (fun r => Y.inputs r m) i]
  ring
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction Geometry
private theorem pair_vectors {p : ℝ} (Y : SharpTriple p) (i : Fin 3) :
    stationarityPair Y.inputs i = Y.inputs (projectionNext i) + Y.inputs (projectionPrev i) := by
  ext m
  exact pair_entries Y i m
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction Geometry
private theorem unit_product {p : ℝ} (Y : SharpTriple p) (i m : Fin 3) :
    _root_.HlawkaSchatten.DiagonalConstruction.lpNorm p (Y.inputs i) * Y.inputUnit i m = Y.inputs i m := by
  unfold SharpTriple.inputUnit
  rw [mul_div_cancel₀ _ (Y.input_pos i).ne']
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction Geometry
private theorem gradient_strictMono {p : ℝ} (hp : 1 < p) : StrictMono (_root_.HlawkaSchatten.powerGradient p) := by
  intro x y hxy
  rw [_root_.HlawkaSchatten.powerGradient_eq_signedPower, _root_.HlawkaSchatten.powerGradient_eq_signedPower]
  exact strictMono_signedPower (sub_pos.mpr hp) hxy
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction Geometry
private theorem stationarity_sum {p : ℝ} (hp : criticalExponent < p)
    (Y : SharpTriple p) (i m : Fin 3) :
    (2 - sharpReciprocal p) * _root_.HlawkaSchatten.powerGradient p (Y.inputUnit i m) +
        _root_.HlawkaSchatten.powerGradient p (Y.pairUnit i m) +
        sharpReciprocal p * _root_.HlawkaSchatten.powerGradient p (stationarityTotal Y.inputs m) =
      ∑ r, _root_.HlawkaSchatten.powerGradient p (Y.pairUnit r m) := by
  have h := Y.stationarity hp i m
  change (2 - sharpReciprocal p) * _root_.HlawkaSchatten.powerGradient p (Y.inputUnit i m) =
    _root_.HlawkaSchatten.powerGradient p (Y.pairUnit (projectionNext i) m) +
      _root_.HlawkaSchatten.powerGradient p (Y.pairUnit (projectionPrev i) m) -
        sharpReciprocal p * _root_.HlawkaSchatten.powerGradient p (stationarityTotal Y.inputs m) at h
  rw [sum_cyclic (fun r => _root_.HlawkaSchatten.powerGradient p (Y.pairUnit r m)) i]
  linear_combination h
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction Geometry
private theorem input_order_of_pair_order {p : ℝ} (hp : criticalExponent < p)
    (Y : SharpTriple p) (i j m : Fin 3) (hB : Y.pairUnit j m ≤ Y.pairUnit i m) :
    Y.inputUnit i m ≤ Y.inputUnit j m := by
  have hp1 : 1 < p := by linarith [two_lt_criticalExponent.trans hp]
  have hA : 0 < 2 - sharpReciprocal p := by linarith [(sharpReciprocal_pos_and_lt_one hp).2]
  have hi := stationarity_sum hp Y i m
  have hj := stationarity_sum hp Y j m
  have hF := (gradient_strictMono hp1).monotone hB
  apply (gradient_strictMono hp1).le_iff_le.mp
  by_contra h
  have hdiff : 0 < _root_.HlawkaSchatten.powerGradient p (Y.inputUnit i m) -
      _root_.HlawkaSchatten.powerGradient p (Y.inputUnit j m) := sub_pos.mpr (lt_of_not_ge h)
  have hprod := mul_pos hA hdiff
  nlinarith only [hi, hj, hF, hprod]
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction Geometry
private theorem pair_upper {p : ℝ} (hp : criticalExponent < p) (Y : SharpTriple p) (i : Fin 3) :
    _root_.HlawkaSchatten.DiagonalConstruction.lpNorm p (stationarityPair Y.inputs i) ≤
      _root_.HlawkaSchatten.DiagonalConstruction.lpNorm p (Y.inputs (projectionNext i)) + _root_.HlawkaSchatten.DiagonalConstruction.lpNorm p (Y.inputs (projectionPrev i)) := by
  rw [pair_vectors]
  exact lpNorm_add (by linarith [two_lt_criticalExponent.trans hp]) _ _
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction Geometry
private theorem pair_ge_min {p : ℝ} (hp : criticalExponent < p)
    (Y : SharpTriple p) (m : Fin 3) (a : ℝ) (ha : 0 ≤ a)
    (hmin : ∀ r : Fin 3, a ≤ Y.inputUnit r m) (k : Fin 3) :
    a ≤ Y.pairUnit k m := by
  change a ≤ stationarityPair Y.inputs k m / _root_.HlawkaSchatten.DiagonalConstruction.lpNorm p (stationarityPair Y.inputs k)
  apply (le_div_iff₀ (Y.pair_pos k)).mpr
  calc
    a * _root_.HlawkaSchatten.DiagonalConstruction.lpNorm p (stationarityPair Y.inputs k) ≤
        a * (_root_.HlawkaSchatten.DiagonalConstruction.lpNorm p (Y.inputs (projectionNext k)) +
          _root_.HlawkaSchatten.DiagonalConstruction.lpNorm p (Y.inputs (projectionPrev k))) :=
      mul_le_mul_of_nonneg_left (pair_upper hp Y k) ha
    _ = _root_.HlawkaSchatten.DiagonalConstruction.lpNorm p (Y.inputs (projectionNext k)) * a +
        _root_.HlawkaSchatten.DiagonalConstruction.lpNorm p (Y.inputs (projectionPrev k)) * a := by ring
    _ ≤ _root_.HlawkaSchatten.DiagonalConstruction.lpNorm p (Y.inputs (projectionNext k)) * Y.inputUnit (projectionNext k) m +
        _root_.HlawkaSchatten.DiagonalConstruction.lpNorm p (Y.inputs (projectionPrev k)) * Y.inputUnit (projectionPrev k) m :=
      add_le_add (mul_le_mul_of_nonneg_left (hmin _) (Y.input_pos _).le)
        (mul_le_mul_of_nonneg_left (hmin _) (Y.input_pos _).le)
    _ = stationarityPair Y.inputs k m := by
      rw [unit_product, unit_product, pair_entries]
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction Geometry
private theorem min_input_lt_total {p : ℝ} (Y : SharpTriple p) (i m : Fin 3)
    (hw : 0 < stationarityTotal Y.inputs m)
    (hmin : ∀ r : Fin 3, Y.inputUnit i m ≤ Y.inputUnit r m) :
    Y.inputUnit i m < stationarityTotal Y.inputs m := by
  have hS : 1 < ∑ r : Fin 3, _root_.HlawkaSchatten.DiagonalConstruction.lpNorm p (Y.inputs r) := by
    simpa only [Fin.sum_univ_three, inputSizeSum] using Y.input_sum_gt_one
  have hS0 : 0 ≤ ∑ r : Fin 3, _root_.HlawkaSchatten.DiagonalConstruction.lpNorm p (Y.inputs r) := by linarith
  have hmean : Y.inputUnit i m * (∑ r : Fin 3, _root_.HlawkaSchatten.DiagonalConstruction.lpNorm p (Y.inputs r)) ≤
      stationarityTotal Y.inputs m := by
    calc
      _ = ∑ r : Fin 3, _root_.HlawkaSchatten.DiagonalConstruction.lpNorm p (Y.inputs r) * Y.inputUnit i m := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro r _
        ring
      _ ≤ ∑ r : Fin 3, _root_.HlawkaSchatten.DiagonalConstruction.lpNorm p (Y.inputs r) * Y.inputUnit r m :=
        Finset.sum_le_sum fun r _ => mul_le_mul_of_nonneg_left (hmin r) (Y.input_pos r).le
      _ = stationarityTotal Y.inputs m := by
        simp only [unit_product, stationarityTotal, Finset.sum_apply]
  by_contra h
  have hlarge : stationarityTotal Y.inputs m ≤ Y.inputUnit i m := le_of_not_gt h
  have hstrict : stationarityTotal Y.inputs m <
      stationarityTotal Y.inputs m * (∑ r : Fin 3, _root_.HlawkaSchatten.DiagonalConstruction.lpNorm p (Y.inputs r)) := by
    simpa only [mul_one] using mul_lt_mul_of_pos_left hS hw
  have hscaled := mul_le_mul_of_nonneg_right hlarge hS0
  exact (not_lt_of_ge (hscaled.trans hmean)) hstrict
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction Geometry
/-- Every nonselected pair in a T column is below the actual total entry. -/
theorem _root_.solution {p : ℝ} (hp : criticalExponent < p)
    (Y : SharpTriple p) (i j m : Fin 3) (hw : 0 < stationarityTotal Y.inputs m)
    (hT : Y.IsTColumn i m) (hji : j ≠ i) :
    Y.pairUnit j m < stationarityTotal Y.inputs m := by
  have hp1 : 1 < p := by linarith [two_lt_criticalExponent.trans hp]
  have hu : 0 < Y.inputUnit i m := div_pos (hT.1 i) (Y.input_pos i)
  have hmin (r : Fin 3) : Y.inputUnit i m ≤ Y.inputUnit r m :=
    input_order_of_pair_order hp Y i r m (hT.2 r)
  have hsmall := min_input_lt_total Y i m hw hmin
  have hpair (r : Fin 3) : Y.inputUnit i m ≤ Y.pairUnit r m :=
    pair_ge_min hp Y m _ hu.le hmin r
  have hN := (gradient_strictMono hp1).monotone (hpair (projectionNext i))
  have hP := (gradient_strictMono hp1).monotone (hpair (projectionPrev i))
  have hsmallG := gradient_strictMono hp1 hsmall
  have hdelta : 0 < 1 - sharpReciprocal p := sub_pos.mpr (sharpReciprocal_pos_and_lt_one hp).2
  have hcharged := mul_lt_mul_of_pos_left hsmallG hdelta
  have hs := Y.stationarity hp i m
  change (2 - sharpReciprocal p) * _root_.HlawkaSchatten.powerGradient p (Y.inputUnit i m) =
    _root_.HlawkaSchatten.powerGradient p (Y.pairUnit (projectionNext i) m) +
      _root_.HlawkaSchatten.powerGradient p (Y.pairUnit (projectionPrev i) m) -
        sharpReciprocal p * _root_.HlawkaSchatten.powerGradient p (stationarityTotal Y.inputs m) at hs
  have hnext : _root_.HlawkaSchatten.powerGradient p (Y.pairUnit (projectionNext i) m) <
      _root_.HlawkaSchatten.powerGradient p (stationarityTotal Y.inputs m) := by nlinarith only [hs, hP, hcharged]
  have hprev : _root_.HlawkaSchatten.powerGradient p (Y.pairUnit (projectionPrev i) m) <
      _root_.HlawkaSchatten.powerGradient p (stationarityTotal Y.inputs m) := by nlinarith only [hs, hN, hcharged]
  rcases index_cases i j with h | h | h
  · exact (hji h).elim
  · subst j
    exact (gradient_strictMono hp1).lt_iff_lt.mp hnext
  · subst j
    exact (gradient_strictMono hp1).lt_iff_lt.mp hprev
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent
