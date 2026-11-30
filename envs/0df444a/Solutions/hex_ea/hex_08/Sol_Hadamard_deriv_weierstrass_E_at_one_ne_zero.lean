-- Prove2me | solution 1 for Hadamard.deriv_weierstrass_E_at_one_ne_zero
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T13:19:02.69605+00:00
-- url     : https://prove2.me/submissions/14538f44-fdf3-40fc-8510-9060b4547ceb

import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Analytic.Basic
import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Analysis.InnerProductSpace.Harmonic.Basic
import Mathlib.Analysis.Calculus.ContDiff.RestrictScalars
import Mathlib.Analysis.InnerProductSpace.Laplacian
import Mathlib.MeasureTheory.Integral.CircleAverage
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Analysis.Complex.TaylorSeries
import Mathlib.Analysis.Analytic.Order
import Mathlib.Analysis.Normed.Module.MultipliableUniformlyOn
import Mathlib.Topology.Algebra.InfiniteSum.UniformOn
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Algebra.Polynomial.Degree.Defs
import Definitions.hex_31.hex_26.Def_FunctionsOfOneComplexVariable_EntireLog
import Definitions.hex_63.hex_d9.Def_FunctionsOfOneComplexVariable_BorelCaratheodory
import Definitions.hex_3f.hex_a7.Def_Hadamard_Basic

set_option autoImplicit false
open Complex Real Filter Topology MeasureTheory
open scoped BigOperators ComplexConjugate
set_option linter.style.longFile 2900
open Hadamard
namespace Hadamard
theorem _root_.solution (p : ℕ) :
    deriv (weierstrass_E p) (1 : ℂ) ≠ 0 := by
  classical
  let poly : ℂ → ℂ := fun w => ∑ k ∈ Finset.range p, w ^ (k + 1) / (k + 1)
  have hpoly_diff : Differentiable ℂ poly := by
    change Differentiable ℂ (fun w : ℂ => ∑ k ∈ Finset.range p, w ^ (k + 1) / (k + 1))
    fun_prop
  have hE_eq : weierstrass_E p = fun w => (1 - w) * Complex.exp (poly w) := by
    funext w; rfl
  have h1 : HasDerivAt (fun w : ℂ => (1 : ℂ) - w) (-1) (1 : ℂ) :=
    (hasDerivAt_id (1 : ℂ)).const_sub (1 : ℂ)
  have hpoly_at : HasDerivAt poly (deriv poly 1) (1 : ℂ) :=
    (hpoly_diff 1).hasDerivAt
  have h2 : HasDerivAt (fun w : ℂ => Complex.exp (poly w))
      (Complex.exp (poly 1) * deriv poly 1) (1 : ℂ) := by
    simpa using hpoly_at.cexp
  have hprod : HasDerivAt (fun w : ℂ => (1 - w) * Complex.exp (poly w))
      ((-1) * Complex.exp (poly 1) + (1 - 1) * (Complex.exp (poly 1) * deriv poly 1)) (1 : ℂ) :=
    h1.mul h2
  have hprod' :
      HasDerivAt (fun w : ℂ => (1 - w) * Complex.exp (poly w))
        (-Complex.exp (poly 1)) (1 : ℂ) := by
    have hzero : (1 : ℂ) - 1 = 0 := by ring
    rw [hzero, zero_mul, add_zero, neg_one_mul] at hprod
    exact hprod
  rw [hE_eq]
  have := hprod'.deriv
  rw [this]
  intro hne
  exact Complex.exp_ne_zero (poly 1) (neg_eq_zero.mp hne)
end Hadamard
