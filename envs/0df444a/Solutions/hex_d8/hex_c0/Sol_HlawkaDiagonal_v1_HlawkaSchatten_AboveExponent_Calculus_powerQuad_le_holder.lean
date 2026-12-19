-- Prove2me | solution 1 for HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Calculus.powerQuad_le_holder
-- status  : ACCEPTED   (prove)
-- author  : @savarin
-- created : 2026-12-17T22:21:16.873481+00:00
-- url     : https://prove2.me/submissions/052bf30e-1f7b-4fdd-adbe-10032c71a8e7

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
namespace HlawkaDiagonal_v1.HlawkaSchatten.DiagonalConstruction
end HlawkaDiagonal_v1.HlawkaSchatten.DiagonalConstruction
set_option autoImplicit false
open scoped BigOperators Topology ContDiff

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Calculus
open HlawkaSchatten.DiagonalConstruction
variable {ι : Type*} [Fintype ι]
/-- The actual quadratic power form has the original finite Holder bound for every p>2. -/
theorem _root_.solution {p : ℝ} (hp : 2 < p) (v h : ι → ℝ) :
    _root_.HlawkaSchatten.DiagonalConstruction.powerQuad p v h ≤ _root_.HlawkaSchatten.DiagonalConstruction.powerSum p v ^ ((p - 2) / p) * _root_.HlawkaSchatten.DiagonalConstruction.powerSum p h ^ (2 / p) := by
  let r := p / (p - 2)
  let q := p / 2
  let f := fun i : ι => |v i| ^ (p - 2)
  let g := fun i : ι => h i ^ 2
  have hp0 : 0 < p := by linarith only [hp]
  have hp2 : 0 < p - 2 := sub_pos.mpr hp
  have hr : 1 < r := by dsimp only [r]; apply (lt_div_iff₀ hp2).mpr; linarith
  have hconj : r.HolderConjugate q := by
    apply Real.holderConjugate_iff.mpr
    refine ⟨hr, ?_⟩
    dsimp only [r, q]
    field_simp [hp0.ne', hp2.ne']
    <;> ring
  have hf (i : ι) : |f i| ^ r = |v i| ^ p := by
    dsimp only [f]
    rw [abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _), ← Real.rpow_mul (abs_nonneg _)]
    congr 1
    dsimp only [r]
    field_simp [hp2.ne']
  have hg (i : ι) : |g i| ^ q = |h i| ^ p := by
    dsimp only [g]
    rw [abs_of_nonneg (sq_nonneg _), ← sq_abs, ← Real.rpow_two,
      ← Real.rpow_mul (abs_nonneg _)]
    congr 1
    dsimp only [q]
    ring
  have hh := Real.inner_le_Lp_mul_Lq Finset.univ f g hconj
  simp only [hf, hg] at hh
  have hhr : 1 / r = (p - 2) / p := by dsimp only [r]; field_simp [hp0.ne', hp2.ne']
  have hhq : 1 / q = 2 / p := by dsimp only [q]; field_simp [hp0.ne']
  rw [hhr, hhq] at hh
  exact hh
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Calculus
