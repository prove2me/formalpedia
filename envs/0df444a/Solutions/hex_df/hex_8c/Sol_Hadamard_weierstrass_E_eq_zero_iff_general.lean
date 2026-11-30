-- Prove2me | solution 1 for Hadamard.weierstrass_E_eq_zero_iff_general
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T13:18:06.723297+00:00
-- url     : https://prove2.me/submissions/3686a15e-77de-4f36-8451-559f11cf83ee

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
theorem _root_.solution (p : ℕ) (w : ℂ) :
    weierstrass_E p w = 0 ↔ w = 1 := by
  constructor
  · intro h
    have h' : (1 - w) * Complex.exp (∑ k ∈ Finset.range p, w ^ (k + 1) / (k + 1)) = 0 := h
    have hcases :
        (1 - w = 0) ∨
          Complex.exp (∑ k ∈ Finset.range p, w ^ (k + 1) / (k + 1)) = 0 := by
      simpa [mul_eq_zero] using h'
    cases hcases with
    | inl h1 =>
        -- `1 - w = 0` gives `w = 1`.
        have : w = 1 := by linear_combination -h1
        exact this
    | inr h2 => exact absurd h2 (Complex.exp_ne_zero _)
  · intro hw
    simp [hw, weierstrass_E]
end Hadamard
