-- Prove2me | solution 1 for HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.SharpTriple.one_t_cost_identity
-- status  : ACCEPTED   (prove)
-- author  : @savarin
-- created : 2026-12-18T04:22:13.769086+00:00
-- url     : https://prove2.me/submissions/dc4d68b8-54dc-4602-8170-18206c5b4db6

import Definitions.hex_bb.hex_1b.Def_HlawkaDiagonal_v1_Data_AboveExponent_Foundation_CriticalExponent
import Definitions.hex_09.hex_25.Def_HlawkaDiagonal_v1_Data_AboveExponent_Foundation_Defs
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
import Theorems.hex_e2.hex_fb.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_sharpReciprocal_pos_and_lt_one
import Theorems.hex_c5.hex_26.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_two_lt_criticalExponent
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
private theorem unit_product {p : ℝ} (Y : SharpTriple p) (i m : Fin 3) :
    _root_.HlawkaSchatten.DiagonalConstruction.lpNorm p (Y.inputs i) * Y.inputUnit i m = Y.inputs i m := by
  unfold SharpTriple.inputUnit
  rw [mul_div_cancel₀ _ (Y.input_pos i).ne']
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction Geometry
private theorem pair_sum {p : ℝ} (Y : SharpTriple p) :
    (∑ i, _root_.HlawkaSchatten.DiagonalConstruction.lpNorm p (stationarityPair Y.inputs i)) =
      pairSizeSum (_root_.HlawkaSchatten.DiagonalConstruction.lpNorm p) (Y.inputs 0) (Y.inputs 1) (Y.inputs 2) := by
  have hv (i : Fin 3) : stationarityPair Y.inputs i =
      Y.inputs (projectionNext i) + Y.inputs (projectionPrev i) := by ext m; exact pair_entries Y i m
  simp [Fin.sum_univ_three, hv, projectionNext, projectionPrev, pairSizeSum,
    add_comm, add_left_comm, add_assoc]
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction Geometry
/-- The cost residual couples both actual pair deficits to the same actual positive-column entries. -/
theorem _root_.solution {p : ℝ} (hp : criticalExponent < p)
    (Y : SharpTriple p) (k : Fin 3) (hw : 0 < stationarityTotal Y.inputs k)
    (hT : Y.IsTColumn k k) :
    let l := sharpReciprocal p
    let alpha := (2 - l) ^ (1 / (p - 1))
    let eta := l ^ (1 / (p - 1))
    let K := (2 - l) ^ (p / (p - 1))
    let L := l ^ (p / (p - 1))
    let a := _root_.HlawkaSchatten.DiagonalConstruction.lpNorm p (Y.inputs (projectionNext k))
    let b := _root_.HlawkaSchatten.DiagonalConstruction.lpNorm p (Y.inputs (projectionPrev k))
    let m := _root_.HlawkaSchatten.DiagonalConstruction.lpNorm p (Y.inputs k)
    let P := alpha * _root_.HlawkaSchatten.DiagonalConstruction.lpNorm p (stationarityPair Y.inputs (projectionNext k))
    let Q := alpha * _root_.HlawkaSchatten.DiagonalConstruction.lpNorm p (stationarityPair Y.inputs (projectionPrev k))
    let z := alpha * Y.inputUnit k k / (eta * stationarityTotal Y.inputs k)
    let t := alpha * Y.inputUnit (projectionPrev k) k / (eta * stationarityTotal Y.inputs k)
    let t' := alpha * Y.inputUnit (projectionNext k) k / (eta * stationarityTotal Y.inputs k)
    let X := alpha * Y.inputUnit (projectionNext k) k / Y.pairUnit k k
    let Z := alpha * Y.inputUnit (projectionPrev k) k / Y.pairUnit k k
    m * (L * (1 - z) - (K + L - 2)) =
      b * (L * (t - Z) + (1 - L) * (1 - Z) + (K + L - 2)) + (b + m - P) +
        a * (L * (t' - X) + (1 - L) * (1 - X) + (K + L - 2)) + (a + m - Q) := by
  dsimp only
  let l := sharpReciprocal p
  let A := 2 - l
  let alpha := A ^ (1 / (p - 1))
  let eta := l ^ (1 / (p - 1))
  let K := A ^ (p / (p - 1))
  let L := l ^ (p / (p - 1))
  let a := _root_.HlawkaSchatten.DiagonalConstruction.lpNorm p (Y.inputs (projectionNext k))
  let b := _root_.HlawkaSchatten.DiagonalConstruction.lpNorm p (Y.inputs (projectionPrev k))
  let m := _root_.HlawkaSchatten.DiagonalConstruction.lpNorm p (Y.inputs k)
  let P := alpha * _root_.HlawkaSchatten.DiagonalConstruction.lpNorm p (stationarityPair Y.inputs (projectionNext k))
  let Q := alpha * _root_.HlawkaSchatten.DiagonalConstruction.lpNorm p (stationarityPair Y.inputs (projectionPrev k))
  let E := alpha * _root_.HlawkaSchatten.DiagonalConstruction.lpNorm p (stationarityPair Y.inputs k)
  let c := alpha / eta
  let z := alpha * Y.inputUnit k k / (eta * stationarityTotal Y.inputs k)
  let t := alpha * Y.inputUnit (projectionPrev k) k / (eta * stationarityTotal Y.inputs k)
  let t' := alpha * Y.inputUnit (projectionNext k) k / (eta * stationarityTotal Y.inputs k)
  let X := alpha * Y.inputUnit (projectionNext k) k / Y.pairUnit k k
  let Z := alpha * Y.inputUnit (projectionPrev k) k / Y.pairUnit k k
  change m * (L * (1 - z) - (K + L - 2)) =
      b * (L * (t - Z) + (1 - L) * (1 - Z) + (K + L - 2)) + (b + m - P) +
        a * (L * (t' - X) + (1 - L) * (1 - X) + (K + L - 2)) + (a + m - Q)
  have hs : 0 < p - 1 := by linarith only [two_lt_criticalExponent.trans hp]
  have hl : 0 < l := (sharpReciprocal_pos_and_lt_one hp).1
  have hA : 0 < A := by dsimp only [A]; linarith only [(sharpReciprocal_pos_and_lt_one hp).2]
  have heta : 0 < eta := Real.rpow_pos_of_pos hl _
  have hpow : p / (p - 1) = 1 + 1 / (p - 1) := by field_simp [hs.ne']; ring
  have hK : K = A * alpha := by dsimp only [K, alpha]; rw [hpow, Real.rpow_add hA, Real.rpow_one]
  have hL : L = l * eta := by dsimp only [L, eta]; rw [hpow, Real.rpow_add hl, Real.rpow_one]
  have hLc : L * c = l * alpha := by rw [hL]; dsimp only [c]; field_simp [heta.ne']
  have htotal : stationarityTotal Y.inputs k =
      b * Y.inputUnit (projectionPrev k) k + a * Y.inputUnit (projectionNext k) k +
        m * Y.inputUnit k k := by
    dsimp only [a, b, m]
    rw [unit_product, unit_product, unit_product]
    have ht : stationarityTotal Y.inputs k = ∑ j, Y.inputs j k := by
      simp only [stationarityTotal, Finset.sum_apply]
    rw [ht, sum_cyclic (fun j => Y.inputs j k) k]
    ring
  have ht : c = b * t + a * t' + m * z := by
    dsimp only [c, t, t', z]
    field_simp [heta.ne', hw.ne']
    linear_combination alpha * htotal
  have hhead : 0 < Y.pairUnit k k := by
    unfold SharpTriple.pairUnit
    apply div_pos _ (Y.pair_pos k)
    rw [pair_entries]
    exact add_pos (hT.1 _) (hT.1 _)
  have hentry : Y.pairUnit k k * _root_.HlawkaSchatten.DiagonalConstruction.lpNorm p (stationarityPair Y.inputs k) =
      b * Y.inputUnit (projectionPrev k) k + a * Y.inputUnit (projectionNext k) k := by
    unfold SharpTriple.pairUnit
    rw [div_mul_cancel₀ _ (Y.pair_pos k).ne', pair_entries]
    dsimp only [a, b]
    rw [unit_product, unit_product]
    ring
  have hpairs : E = b * Z + a * X := by
    dsimp only [E, Z, X]
    field_simp [hhead.ne']
    linear_combination alpha * hentry
  have hglobal : _root_.HlawkaSchatten.DiagonalConstruction.lpNorm p (stationarityPair Y.inputs (projectionNext k)) +
        _root_.HlawkaSchatten.DiagonalConstruction.lpNorm p (stationarityPair Y.inputs (projectionPrev k)) + _root_.HlawkaSchatten.DiagonalConstruction.lpNorm p (stationarityPair Y.inputs k) =
      A * (a + b + m) + l := by
    have hh := Y.cost_eq
    rw [Y.total_one] at hh
    have hpairsum := pair_sum Y
    rw [sum_cyclic (fun i => _root_.HlawkaSchatten.DiagonalConstruction.lpNorm p (stationarityPair Y.inputs i)) k] at hpairsum
    have hinput : inputSizeSum (_root_.HlawkaSchatten.DiagonalConstruction.lpNorm p) (Y.inputs 0) (Y.inputs 1) (Y.inputs 2) = a + b + m := by
      dsimp only [a, b, m]
      have hi := sum_cyclic (fun i => _root_.HlawkaSchatten.DiagonalConstruction.lpNorm p (Y.inputs i)) k
      simp only [Fin.sum_univ_three, inputSizeSum] at hi ⊢
      linarith only [hi]
    rw [hinput] at hh
    dsimp only [A, l]
    nlinarith only [hh, hpairsum]
  have hcost : P + Q + E = K * (a + b + m) + L * c := by
    dsimp only [P, Q, E]
    rw [hK, hLc]
    linear_combination alpha * hglobal
  linear_combination L * ht + hcost - hpairs
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent
