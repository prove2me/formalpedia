-- Prove2me | solution 1 for HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLow.LowParameters.functional_two_knot_strict
-- status  : ACCEPTED   (prove)
-- author  : @savarin
-- created : 2026-12-18T02:21:13.090689+00:00
-- url     : https://prove2.me/submissions/22ebe100-82e2-4532-8d15-868e1164d2f5

import Definitions.hex_8b.hex_b8.Def_HlawkaDiagonal_v1_Data_FinalSupport_AboveExponent_Checks_MainLowArgumentDomains
import Definitions.hex_45.hex_64.Def_HlawkaDiagonal_v1_Data_FinalSupport_AboveExponent_Checks_MainLowContract
import Definitions.hex_6a.hex_3c.Def_HlawkaDiagonal_v1_Data_FinalSupport_AboveExponent_Checks_MainLowFunctional
import Definitions.hex_02.hex_09.Def_HlawkaDiagonal_v1_Data_FinalSupport_AboveExponent_Checks_MainLowScalarFunctional
import Definitions.hex_de.hex_dd.Def_HlawkaDiagonal_v1_Data_FinalSupport_AboveExponent_Checks_MainLowValue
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
import Theorems.hex_ba.hex_84.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_Checks_MainLow_LowParameters_functional_knot_value
import Theorems.hex_43.hex_04.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_Checks_MainLow_LowParameters_scalarFunctional_convex
import Theorems.hex_66.hex_dd.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_Checks_MainLow_LowParameters_target_cast
import Theorems.hex_30.hex_76.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_original_low_two_knot_strict
set_option autoImplicit false
open scoped BigOperators Topology ContDiff

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLow

private theorem affine_sum_convex {ι : Type*} [Fintype ι]
    (f : ι → ℝ → ℝ) (tau alpha beta : ℝ)
    (hf : ∀ i, ConvexOn ℝ (Set.Ici tau) (f i)) :
    ConvexOn ℝ (Set.Ici tau) (fun t : ℝ => alpha * t + beta + ∑ i, f i t) := by
  refine ⟨convex_Ici _, ?_⟩
  intro x hx y hy a b ha hb hab
  have hs := Finset.sum_le_sum (fun i (_ : i ∈ (Finset.univ : Finset ι)) =>
    (hf i).2 hx hy ha hb hab)
  simp only [smul_eq_mul, Finset.sum_add_distrib, ← Finset.mul_sum] at hs ⊢
  have he : a * beta + b * beta = beta := by rw [← add_mul, hab, one_mul]
  nlinarith only [hs, he]
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLow

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLow

/-- The original D supported functional is convex on every positive reciprocal-exponent interval. -/
private theorem LowParameters.dFunctional_convex (P : LowParameters) (hP : P.Admissible)
    (i : Fin 3) (d : ℝ) (y : ℕ → ℝ) {tau : ℝ} (htau : 0 < tau)
    (hy : ∀ j : Fin 4, 0 ≤ y j.val) :
    ConvexOn ℝ (Set.Ici tau) (fun t : ℝ => P.dFunctional t i d y) := by
  have hf := affine_sum_convex (fun j t => P.scalarFunctional t i d j (y j.val)) tau
    (2 * d) 0 (fun j => P.scalarFunctional_convex hP i d j (hy j) htau)
  simpa only [LowParameters.dFunctional, add_zero, mul_assoc, mul_comm, mul_left_comm] using hf
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLow

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLow

/-- The original T endpoint functional is convex, including its constant H=1 branch. -/
private theorem LowParameters.tFunctional_convex (P : LowParameters) (hP : P.Admissible)
    (rho : ℚ) (y : ℕ → ℝ) {tau : ℝ} (htau : 0 < tau)
    (hy : ∀ j : Fin 3, 0 ≤ y j.val) :
    ConvexOn ℝ (Set.Ici tau) (fun t : ℝ => P.tFunctional t rho y) := by
  by_cases hr : rho = 1
  · simpa only [LowParameters.tFunctional, hr, ite_true] using
      (convexOn_const ((∑ j : Fin 4, (P.C j 2 : ℝ)) - 2 * (P.C 3 2 : ℝ) +
        (P.e 0 : ℝ) + (P.e 1 : ℝ) + (P.e 2 : ℝ)) (convex_Ici tau))
  · let d : ℝ := (if rho = 0 then P.weights 2 else P.weights 3 : ℚ)
    let c : ℝ := if rho = 0 then 0 else 1
    let alpha : ℝ := (2 + (10253 / 20000 : ℝ) * (rho : ℝ)) * d +
      (P.C 3 2 : ℝ) * c * (11 / 15)
    let beta : ℝ := (57 / 200 : ℝ) * (rho : ℝ) * d -
      (P.C 3 2 : ℝ) * c * (7 / 10)
    have hf := affine_sum_convex
      (fun j : Fin 3 => fun t => P.scalarFunctional t 2 d j.castSucc (y j.val))
      tau alpha beta (fun j => P.scalarFunctional_convex hP 2 d j.castSucc (hy j) htau)
    have hid (t : ℝ) : P.tFunctional t rho y =
        alpha * t + beta + ∑ j : Fin 3, P.scalarFunctional t 2 d j.castSucc (y j.val) := by
      by_cases hzero : rho = 0 <;>
        simp only [LowParameters.tFunctional, hr, ite_false, hzero, ite_true, alpha, beta, c, d]
        <;> ring <;> norm_num
    simpa only [hid] using hf
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLow

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLow

/-- The full original functional has convex dependence with one SAME angular argument array. -/
private theorem LowParameters.functional_convex (P : LowParameters) (hP : P.Admissible)
    (b : Fin 2) (y : ℕ → ℕ → ℝ) {tau : ℝ} (htau : 0 < tau)
    (hD0 : ∀ j : Fin 4, 0 ≤ y 0 j.val) (hD1 : ∀ j : Fin 4, 0 ≤ y 1 j.val)
    (hT : ∀ j : Fin 3, 0 ≤ y 2 j.val) :
    ConvexOn ℝ (Set.Ici tau) (fun t : ℝ => P.functional t b y) := by
  exact ((P.dFunctional_convex hP 0 (P.weights 0 : ℝ) (y 0) htau hD0).add
    (P.dFunctional_convex hP 1 (P.weights 1 : ℝ) (y 1) htau hD1)).add
      (P.tFunctional_convex hP (P.endpoints b) (y 2) htau hT)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLow

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLow

/-- Original strict finite bounds at both knots pay the full CLOSED exponent segment. -/
theorem _root_.solution (P : LowParameters) (hP : P.Admissible)
    (b : Fin 2) (y : ℕ → ℕ → ℝ) {t : ℝ}
    (ht : t ∈ Set.Icc (1 / 2 : ℝ) (10 / 17 : ℝ))
    (hD0 : ∀ j : Fin 4, 0 ≤ y 0 j.val) (hD1 : ∀ j : Fin 4, 0 ≤ y 1 j.val)
    (hT : ∀ j : Fin 3, 0 ≤ y 2 j.val)
    (hk : ∀ knot : Fin 2, (P.expectedSignature knot.val).value (lowChoose b) y <
      ((P.expectedSignature knot.val).target : ℝ)) :
    P.functional t b y <
      (2 - ((29747 / 20000 : ℝ) - (57 / 200 : ℝ) / t)) *
        (∑ j : Fin 3, (P.point j : ℝ)) +
      ((29747 / 20000 : ℝ) - (57 / 200 : ℝ) / t) +
      (∑ j : Fin 4, (P.e j : ℝ)) + (P.u : ℝ) := by
  have hlo := hk (0 : Fin 2)
  have hhi := hk (1 : Fin 2)
  rw [P.functional_knot_value, P.target_cast] at hlo hhi
  norm_num [Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four, Matrix.head_cons, Matrix.tail_cons, lowKnotT, knotL] at hlo hhi
  have hS : (1 : ℝ) ≤ ∑ j : Fin 3, (P.point j : ℝ) := by
    exact_mod_cast hP.2.2.2.2.2
  have h := original_low_two_knot_strict
    (B := (∑ j : Fin 4, (P.e j : ℝ)) + (P.u : ℝ))
    (P.functional_convex hP b y (by norm_num) hD0 hD1 hT) ht hS
    (by norm_num [Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four, Matrix.head_cons, Matrix.tail_cons, add_assoc] at hlo ⊢ <;> assumption)
    (by norm_num [Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four, Matrix.head_cons, Matrix.tail_cons, add_assoc] at hhi ⊢ <;> assumption)
  simpa only [add_assoc] using h
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLow
