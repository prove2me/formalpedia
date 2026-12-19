-- Prove2me | solution 1 for HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Geometry.rowForm_nonneg_of_cost_eq
-- status  : ACCEPTED   (prove)
-- author  : @savarin
-- created : 2026-12-17T22:13:56.019757+00:00
-- url     : https://prove2.me/submissions/04fd9b5c-3dd5-4c99-8284-a5f6d4403321

import Definitions.hex_09.hex_25.Def_HlawkaDiagonal_v1_Data_AboveExponent_Foundation_Defs
import Definitions.hex_bf.hex_2f.Def_HlawkaDiagonal_v1_Data_AboveExponent_Geometry_Stationarity
import Definitions.hex_a6.hex_da.Def_HlawkaDiagonal_v1_Data_FinalSupport_AboveExponent_Geometry_AllRow
import Definitions.hex_f1.hex_24.Def_HlawkaSchatten_DiagonalConstruction_Basic
import Definitions.hex_da.hex_a2.Def_HlawkaSchatten_DiagonalConstruction_NormHessian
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
import Theorems.hex_99.hex_f6.Thm_HlawkaDiagonal_v1_HlawkaSchatten_DiagonalConstruction_lpNorm_rpow
import Theorems.hex_df.hex_3b.Thm_HlawkaDiagonal_v1_HlawkaSchatten_DiagonalConstruction_powerSum_eq_lpNorm_rpow
import Theorems.hex_bc.hex_f3.Thm_HlawkaDiagonal_v1_HlawkaSchatten_DiagonalConstruction_powerSum_root_pred
namespace HlawkaDiagonal_v1.HlawkaSchatten
end HlawkaDiagonal_v1.HlawkaSchatten
namespace HlawkaDiagonal_v1.HlawkaSchatten.DiagonalConstruction
end HlawkaDiagonal_v1.HlawkaSchatten.DiagonalConstruction
set_option autoImplicit false
open scoped BigOperators Topology ContDiff

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Geometry
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction Filter
open scoped Topology
/-- The appended actual norm equals its power-mass extension, including zero mass. -/
private theorem lpNorm_appendedCoordinate {n : ℕ} {p : ℝ} (hp : 2 < p)
    (v : Fin n → ℝ) (a : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    _root_.HlawkaSchatten.DiagonalConstruction.lpNorm p (appendedCoordinate p v a t) = appendedNorm p (_root_.HlawkaSchatten.DiagonalConstruction.lpNorm p v) a t := by
  have hp0 : 0 < p := by linarith
  have hv : (∑ j, |v j| ^ p) = _root_.HlawkaSchatten.DiagonalConstruction.lpNorm p v ^ p := by
    simpa only [Real.norm_eq_abs] using (lpNorm_rpow hp0 v).symm
  change ((∑ j, ‖appendedCoordinate p v a t j‖ ^ p) ^ (1 / p)) = _
  unfold appendedCoordinate
  simp only [Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ, Real.norm_eq_abs]
  rw [abs_mul, abs_of_nonneg (Real.rpow_nonneg ht _),
    Real.mul_rpow (Real.rpow_nonneg ht _) (abs_nonneg a), ← Real.rpow_mul ht,
    one_div_mul_cancel hp0.ne', Real.rpow_one, hv]
  unfold appendedNorm
  congr 1
  ring
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Geometry

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Geometry
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction Filter
open scoped Topology
/-- Differentiate the positive-base extension, not the root of the mass parameter. -/
private theorem hasDerivAt_appendedNorm {n : ℕ} {p : ℝ} (hp : 2 < p)
    (v : Fin n → ℝ) (a : ℝ) (hv : 0 < _root_.HlawkaSchatten.DiagonalConstruction.lpNorm p v) :
    HasDerivAt (fun t : ℝ => appendedNorm p (_root_.HlawkaSchatten.DiagonalConstruction.lpNorm p v) a t)
      (|a| ^ p / (p * _root_.HlawkaSchatten.DiagonalConstruction.lpNorm p v ^ (p - 1))) 0 := by
  have hp0 : 0 < p := by linarith
  have hroot : (_root_.HlawkaSchatten.DiagonalConstruction.lpNorm p v ^ p) ^ (1 / p - 1) = (_root_.HlawkaSchatten.DiagonalConstruction.lpNorm p v ^ (p - 1))⁻¹ := by
    rw [← powerSum_eq_lpNorm_rpow hp0]
    exact powerSum_root_pred hp0 v
  have hd := (((hasDerivAt_id (0 : ℝ)).mul_const (|a| ^ p)).const_add
    (_root_.HlawkaSchatten.DiagonalConstruction.lpNorm p v ^ p)).rpow_const (p := 1 / p)
      (Or.inl (by simpa only [id_eq, zero_mul, add_zero] using
        (Real.rpow_pos_of_pos hv p).ne'))
  simp only [id_eq, one_mul, zero_mul, add_zero, hroot] at hd
  convert! hd using 1
  simp only [div_eq_mul_inv, mul_inv_rev]
  ring
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Geometry

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Geometry
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction Filter
open scoped Topology
private theorem appendedNorm_lpNorm_zero {n : ℕ} {p : ℝ} (hp : 0 < p)
    (v : Fin n → ℝ) (a : ℝ) : appendedNorm p (_root_.HlawkaSchatten.DiagonalConstruction.lpNorm p v) a 0 = _root_.HlawkaSchatten.DiagonalConstruction.lpNorm p v := by
  rw [appendedNorm, zero_mul, add_zero, ← Real.rpow_mul (lpNorm_nonneg p v),
    mul_one_div_cancel hp.ne', Real.rpow_one]
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Geometry

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Geometry
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction Filter
open scoped Topology
private theorem stationarityTotal_eq_three {n : ℕ} (X : Fin 3 → Fin n → ℝ) :
    stationarityTotal X = X 0 + X 1 + X 2 := Fin.sum_univ_three _
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Geometry

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Geometry
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction Filter
open scoped Topology
private theorem inputSizeSum_eq_sum {n : ℕ} (p : ℝ) (X : Fin 3 → Fin n → ℝ) :
    inputSizeSum (_root_.HlawkaSchatten.DiagonalConstruction.lpNorm p) (X 0) (X 1) (X 2) = ∑ i, _root_.HlawkaSchatten.DiagonalConstruction.lpNorm p (X i) := by
  simp only [inputSizeSum, Fin.sum_univ_three]
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Geometry

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Geometry
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction Filter
open scoped Topology
private theorem pairSizeSum_eq_sum {n : ℕ} (p : ℝ) (X : Fin 3 → Fin n → ℝ) :
    pairSizeSum (_root_.HlawkaSchatten.DiagonalConstruction.lpNorm p) (X 0) (X 1) (X 2) =
      ∑ i, _root_.HlawkaSchatten.DiagonalConstruction.lpNorm p (stationarityPair X i) := by
  have h0 : stationarityPair X 0 = X 1 + X 2 := by
    rw [stationarityPair, stationarityTotal_eq_three]
    module
  have h1 : stationarityPair X 1 = X 0 + X 2 := by
    rw [stationarityPair, stationarityTotal_eq_three]
    module
  have h2 : stationarityPair X 2 = X 0 + X 1 := by
    rw [stationarityPair, stationarityTotal_eq_three]
    module
  simp only [pairSizeSum, Fin.sum_univ_three, h0, h1, h2]
  ring
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Geometry

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Geometry
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction Filter
open scoped Topology
private theorem appendedCoordinate_total {n : ℕ} (p t : ℝ)
    (X : Fin 3 → Fin n → ℝ) (r : Fin 3 → ℝ) :
    stationarityTotal (fun i => appendedCoordinate p (X i) (r i) t) =
      appendedCoordinate p (stationarityTotal X) (scalarTotal r) t := by
  ext k
  refine Fin.cases ?_ (fun j => ?_) k
  · simp [stationarityTotal, scalarTotal, appendedCoordinate, Finset.mul_sum]
  · simp [stationarityTotal, appendedCoordinate]
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Geometry

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Geometry
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction Filter
open scoped Topology
private theorem appendedCoordinate_pair {n : ℕ} (p t : ℝ)
    (X : Fin 3 → Fin n → ℝ) (r : Fin 3 → ℝ) (i : Fin 3) :
    stationarityPair (fun j => appendedCoordinate p (X j) (r j) t) i =
      appendedCoordinate p (stationarityPair X i) (scalarPair r i) t := by
  rw [stationarityPair, appendedCoordinate_total]
  ext k
  refine Fin.cases ?_ (fun j => ?_) k
  · simp [appendedCoordinate, scalarPair, mul_sub]
  · simp [appendedCoordinate, stationarityPair]
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Geometry

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Geometry
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction Filter
open scoped Topology
private noncomputable def rowExtensionCost {n : ℕ} (p ell : ℝ)
    (X : Fin 3 → Fin n → ℝ) (r : Fin 3 → ℝ) (t : ℝ) : ℝ :=
  (2 - ell) * (∑ i, appendedNorm p (_root_.HlawkaSchatten.DiagonalConstruction.lpNorm p (X i)) (r i) t) +
    ell * appendedNorm p (_root_.HlawkaSchatten.DiagonalConstruction.lpNorm p (stationarityTotal X)) (scalarTotal r) t -
      ∑ i, appendedNorm p (_root_.HlawkaSchatten.DiagonalConstruction.lpNorm p (stationarityPair X i)) (scalarPair r i) t
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Geometry

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Geometry
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction Filter
open scoped Topology
private theorem hasDerivAt_rowExtensionCost {n : ℕ} {p : ℝ} (hp : 2 < p) (ell : ℝ)
    (X : Fin 3 → Fin n → ℝ) (r : Fin 3 → ℝ)
    (hx : ∀ i, 0 < _root_.HlawkaSchatten.DiagonalConstruction.lpNorm p (X i)) (hb : ∀ i, 0 < _root_.HlawkaSchatten.DiagonalConstruction.lpNorm p (stationarityPair X i))
    (hw : 0 < _root_.HlawkaSchatten.DiagonalConstruction.lpNorm p (stationarityTotal X)) :
    HasDerivAt (rowExtensionCost p ell X r) (rowForm p ell X r / p) 0 := by
  have hi (i : Fin 3) := hasDerivAt_appendedNorm hp (X i) (r i) (hx i)
  have ht := hasDerivAt_appendedNorm hp (stationarityTotal X) (scalarTotal r) hw
  have hj (i : Fin 3) :=
    hasDerivAt_appendedNorm hp (stationarityPair X i) (scalarPair r i) (hb i)
  have hh := (((HasDerivAt.fun_sum (u := Finset.univ) (fun i _ => hi i)).const_mul
    (2 - ell)).add (ht.const_mul ell)).sub
      (HasDerivAt.fun_sum (u := Finset.univ) (fun i _ => hj i))
  convert! hh using 1
  simp only [rowForm, Fin.sum_univ_three, div_eq_mul_inv, mul_inv_rev]
  ring
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Geometry

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Geometry
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction Filter
open scoped Topology
/-- Global cost in the enlarged dimension gives the form for every real scalar row. -/
theorem _root_.solution {n : ℕ} {p ell : ℝ} (hp : 2 < p)
    (hcost : ∀ a b c : Fin (n + 1) → ℝ, pairSizeSum (_root_.HlawkaSchatten.DiagonalConstruction.lpNorm p) a b c ≤
      (2 - ell) * inputSizeSum (_root_.HlawkaSchatten.DiagonalConstruction.lpNorm p) a b c + ell * _root_.HlawkaSchatten.DiagonalConstruction.lpNorm p (a + b + c))
    (X : Fin 3 → Fin n → ℝ)
    (heq : pairSizeSum (_root_.HlawkaSchatten.DiagonalConstruction.lpNorm p) (X 0) (X 1) (X 2) =
      (2 - ell) * inputSizeSum (_root_.HlawkaSchatten.DiagonalConstruction.lpNorm p) (X 0) (X 1) (X 2) +
        ell * _root_.HlawkaSchatten.DiagonalConstruction.lpNorm p (stationarityTotal X))
    (hx : ∀ i, 0 < _root_.HlawkaSchatten.DiagonalConstruction.lpNorm p (X i)) (hb : ∀ i, 0 < _root_.HlawkaSchatten.DiagonalConstruction.lpNorm p (stationarityPair X i))
    (hw : 0 < _root_.HlawkaSchatten.DiagonalConstruction.lpNorm p (stationarityTotal X)) (r : Fin 3 → ℝ) :
    0 ≤ rowForm p ell X r := by
  have hp0 : 0 < p := by linarith
  have hzero : rowExtensionCost p ell X r 0 = 0 := by
    simp only [rowExtensionCost, appendedNorm_lpNorm_zero hp0]
    rw [inputSizeSum_eq_sum, pairSizeSum_eq_sum] at heq
    linarith [heq]
  have hnonneg (t : ℝ) (ht : 0 ≤ t) : 0 ≤ rowExtensionCost p ell X r t := by
    let V := fun i => appendedCoordinate p (X i) (r i) t
    have hh := hcost (V 0) (V 1) (V 2)
    rw [inputSizeSum_eq_sum p V, pairSizeSum_eq_sum p V,
      ← stationarityTotal_eq_three V] at hh
    dsimp only [V] at hh
    simp only [appendedCoordinate_total, appendedCoordinate_pair,
      lpNorm_appendedCoordinate hp _ _ ht] at hh
    unfold rowExtensionCost
    linarith [hh]
  have hd := hasDerivAt_rowExtensionCost hp ell X r hx hb hw
  have hq : 0 ≤ rowForm p ell X r / p := by
    apply ge_of_tendsto hd.tendsto_slope_zero_right
    filter_upwards [self_mem_nhdsWithin] with t ht
    have ht0 : 0 < t := ht
    simpa only [zero_add, hzero, sub_zero, smul_eq_mul] using
      mul_nonneg (inv_nonneg.mpr ht0.le) (hnonneg t ht0.le)
  simpa only [zero_mul] using (le_div_iff₀ hp0).mp hq
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Geometry
