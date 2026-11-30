-- Prove2me | Theorems.hex_11.hex_8d.Thm_Hadamard_norm_le_maxModulus_on_circle
-- name    : Hadamard.norm_le_maxModulus_on_circle
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T10:26:34.146982+00:00
-- url     : https://prove2.me/theorems/118d04b0-8c09-4396-89bc-adae0eaa2fd9
-- title:
--   Hadamard: norm le max Modulus on circle
-- statement:
--   On a circle `‖z‖ = r`, the pointwise value is bounded by the maximal modulus `M(f,r)`.
--
--   This follows directly from the definition of `maxModulus` as a supremum over the circle.
--
--   Source: https://github.com/nicholasbulka/li-criterion-rh-equivalence-lean/blob/35df682f3b709ffe5fbcfdd452dfa964bd622b87/Hadamard/Basic.lean#L72-L91
-- source:
--   https://github.com/nicholasbulka/li-criterion-rh-equivalence-lean/blob/35df682f3b709ffe5fbcfdd452dfa964bd622b87/Hadamard/Basic.lean#L72-L91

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

theorem Hadamard.norm_le_maxModulus_on_circle (f : ℂ → ℂ) (hf : Continuous f)
    {r : ℝ} {z : ℂ} (hz : ‖z‖ = r) : ‖f z‖ ≤ maxModulus f r := by sorry
