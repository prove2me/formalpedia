-- Prove2me | solution 1 for HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.integratingFactor_quadratic_bound
-- status  : ACCEPTED   (prove)
-- author  : @savarin
-- created : 2026-12-17T21:55:58.203403+00:00
-- url     : https://prove2.me/submissions/da4d2235-8543-46a1-a28c-4a1f25e83ceb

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
set_option autoImplicit false
open scoped BigOperators Topology ContDiff

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent

/-- A closed-interval differential bound gives the precise affine-integrand estimate. -/
theorem _root_.solution {c h B D N : ℝ} {g g' : ℝ → ℝ}
    (hh : 0 ≤ h) (hg : ∀ z ∈ Set.Icc 0 h, HasDerivAt g (g' z) z)
    (hzero : 0 ≤ g 0)
    (hlower : ∀ z ∈ Set.Icc 0 h,
      -(Real.exp (c * h) * N * (B + D * z)) ≤
        Real.exp (c * (z - h)) * (g' z + c * g z)) :
    -g h ≤ Real.exp (c * h) * N * (B * h + D / 2 * h ^ 2) := by
  let E := Real.exp (c * h) * N
  let f : ℝ → ℝ := fun z => Real.exp (c * (z - h)) * g z + E * (B * z + D / 2 * z ^ 2)
  let f' : ℝ → ℝ := fun z => Real.exp (c * (z - h)) * (g' z + c * g z) + E * (B + D * z)
  have hd (z : ℝ) (hz : z ∈ Set.Icc 0 h) : HasDerivAt f (f' z) z := by
    have hexp : HasDerivAt (fun t : ℝ => Real.exp (c * (t - h)))
        (Real.exp (c * (z - h)) * c) z := by
      convert! (((hasDerivAt_id z).sub_const h).const_mul c).exp using 1 <;>
        simp only [id_eq, mul_one]
    have hpoly : HasDerivAt (fun t : ℝ => B * t + D / 2 * t ^ 2) (B + D * z) z := by
      convert! (((hasDerivAt_id z).const_mul B).add
        (((hasDerivAt_id z).pow 2).const_mul (D / 2))) using 1 <;>
        simp only [id_eq, mul_one, Nat.cast_ofNat, pow_one]
      ring
    have hs := (hexp.mul (hg z hz)).add (hpoly.const_mul E)
    convert! hs using 1
    dsimp only [f', E]
    ring
  have hc : ContinuousOn f (Set.Icc 0 h) := fun z hz => (hd z hz).continuousAt.continuousWithinAt
  have hmono : MonotoneOn f (Set.Icc 0 h) := by
    apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc (0 : ℝ) h) hc
    · intro z hz
      exact (hd z (interior_subset hz)).hasDerivWithinAt
    · intro z hz
      dsimp only [f', E]
      have hn := hlower z (interior_subset hz)
      linarith only [hn]
  have h0 : 0 ≤ f 0 := by
    simp only [f, mul_zero, zero_pow (by decide : 2 ≠ 0), add_zero]
    exact mul_nonneg (Real.exp_pos _).le hzero
  have hlast := h0.trans (hmono ⟨le_rfl, hh⟩ ⟨hh, le_rfl⟩ hh)
  have he : f h = g h + E * (B * h + D / 2 * h ^ 2) := by
    simp only [f, sub_self, mul_zero, Real.exp_zero, one_mul]
  rw [he] at hlast
  dsimp only [E] at hlast
  linarith only [hlast]
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent
