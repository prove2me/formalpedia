-- Prove2me | solution 1 for Hadamard.weierstrass_E_continuous
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T10:33:30.414948+00:00
-- url     : https://prove2.me/submissions/3fd77a04-59a1-47a6-9ea9-2895d229495c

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
theorem _root_.solution (p : ℕ) : Continuous (weierstrass_E p) := by
  -- The function is continuous as a product of continuous functions
  unfold weierstrass_E
  apply Continuous.mul
  · -- (1 - w) is continuous
    fun_prop
  · -- exp(sum) is continuous
    apply Complex.continuous_exp.comp
    -- The finite sum is continuous
    apply continuous_finsetSum
    intro k _
    -- w^(k+1) / (k+1) is continuous
    apply Continuous.div_const
    fun_prop
end Hadamard
