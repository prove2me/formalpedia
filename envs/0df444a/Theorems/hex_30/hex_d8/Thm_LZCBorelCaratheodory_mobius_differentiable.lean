-- Prove2me | Theorems.hex_30.hex_d8.Thm_LZCBorelCaratheodory_mobius_differentiable
-- name    : LZCBorelCaratheodory.mobius_differentiable
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T09:25:21.812939+00:00
-- url     : https://prove2.me/theorems/30d8b391-c50e-4f4c-a3ed-4c1fa7340fe8
-- title:
--   LZCBorel Caratheodory: mobius differentiable
-- statement:
--   The Möbius transformation mobius a is differentiable where 2*a - w ≠ 0.
--
--   Source: https://github.com/nicholasbulka/li-criterion-rh-equivalence-lean/blob/35df682f3b709ffe5fbcfdd452dfa964bd622b87/FunctionsOfOneComplexVariable/BorelCaratheodory.lean#L162-L170
-- source:
--   https://github.com/nicholasbulka/li-criterion-rh-equivalence-lean/blob/35df682f3b709ffe5fbcfdd452dfa964bd622b87/FunctionsOfOneComplexVariable/BorelCaratheodory.lean#L162-L170

import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Analytic.Basic
import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Topology.MetricSpace.Basic
import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Analysis.Complex.AbsMax
import Definitions.hex_63.hex_d9.Def_FunctionsOfOneComplexVariable_BorelCaratheodory
set_option autoImplicit false
open Complex Real Filter Topology
open scoped BigOperators ComplexConjugate
open LZCBorelCaratheodory
noncomputable section

theorem LZCBorelCaratheodory.mobius_differentiable (a : ℝ) (w : ℂ) (hw : (2 * a : ℂ) - w ≠ 0) :
    DifferentiableAt ℂ (mobius a) w := by sorry
