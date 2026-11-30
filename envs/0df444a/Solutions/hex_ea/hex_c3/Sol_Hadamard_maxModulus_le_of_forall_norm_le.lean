-- Prove2me | solution 1 for Hadamard.maxModulus_le_of_forall_norm_le
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T10:26:43.463359+00:00
-- url     : https://prove2.me/submissions/1524e8dd-3e1d-49e3-8409-c1884a1a6909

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
theorem _root_.solution (f : ℂ → ℂ) (_hf : Continuous f) {r A : ℝ} (hr : 0 ≤ r)
    (hA : ∀ z : ℂ, ‖z‖ = r → ‖f z‖ ≤ A) : maxModulus f r ≤ A := by
  have hne : ({y : ℝ | ∃ ζ : ℂ, ‖ζ‖ = r ∧ y = ‖f ζ‖}).Nonempty := by
    refine ⟨‖f (r : ℂ)‖, ?_⟩
    refine ⟨(r : ℂ), ?_, rfl⟩
    simp [hr]
  have : sSup {y : ℝ | ∃ ζ : ℂ, ‖ζ‖ = r ∧ y = ‖f ζ‖} ≤ A := by
    refine csSup_le hne ?_
    rintro y ⟨ζ, hζ, rfl⟩
    exact hA ζ hζ
  simpa [maxModulus] using this
end Hadamard
