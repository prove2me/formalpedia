-- Prove2me | Theorems.hex_25.hex_bb.Thm_UnitaryProducts_Corrector_positiveFrameSeries_ofReal
-- name    : UnitaryProducts.Corrector.positiveFrameSeries_ofReal
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T18:08:02.517459+00:00
-- url     : https://prove2.me/theorems/25bbb73f-71ad-5338-b7a9-676a9431360b
-- title:
--   Corrector: positive Frame Series of Real
-- statement:
--   The positive coefficient series is real on the real axis and even.
--
--   Source: https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Corrector/FrameMultiplier.lean#L53-L61
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Corrector/FrameMultiplier.lean#L53-L61

module
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.LinearAlgebra.Matrix.FiniteDimensional
public import Mathlib.Topology.Algebra.Module.FiniteDimension
public import Definitions.hex_80.hex_9e.Def_UnitaryProducts_Corrector_FrameOperator
public import Definitions.hex_d7.hex_e6.Def_UnitaryProducts_Corrector_FrameMultiplier
set_option autoImplicit true
@[expose] public section
public section
open scoped BigOperators Matrix.Norms.L2Operator
open Real
noncomputable section
open UnitaryProducts UnitaryProducts.Corrector

theorem UnitaryProducts.Corrector.positiveFrameSeries_ofReal (x : ℝ) :
    positiveFrameSeries (x : ℂ) = (frameBound |x| : ℂ) := by sorry
