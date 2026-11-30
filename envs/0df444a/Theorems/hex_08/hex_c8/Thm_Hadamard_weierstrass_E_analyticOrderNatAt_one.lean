-- Prove2me | Theorems.hex_08.hex_c8.Thm_Hadamard_weierstrass_E_analyticOrderNatAt_one
-- name    : Hadamard.weierstrass_E_analyticOrderNatAt_one
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T13:26:06.211745+00:00
-- url     : https://prove2.me/theorems/08c8e2ef-aac1-5da7-afcf-276b6b1d10b3
-- title:
--   Hadamard: weierstrass E analytic Order Nat At one
-- statement:
--   `E_p` has `analyticOrderNatAt` equal to 1 at `w = 1`.
--
--   Source: https://github.com/nicholasbulka/li-criterion-rh-equivalence-lean/blob/35df682f3b709ffe5fbcfdd452dfa964bd622b87/Hadamard/Basic.lean#L517-L521
-- source:
--   https://github.com/nicholasbulka/li-criterion-rh-equivalence-lean/blob/35df682f3b709ffe5fbcfdd452dfa964bd622b87/Hadamard/Basic.lean#L517-L521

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

theorem Hadamard.weierstrass_E_analyticOrderNatAt_one (p : ℕ) :
    analyticOrderNatAt (weierstrass_E p) (1 : ℂ) = 1 := by sorry
