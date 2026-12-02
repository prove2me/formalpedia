-- Prove2me | Theorems.hex_20.hex_1c.Thm_UnitaryProducts_WalkCut_complexFrameMult_ofReal
-- name    : UnitaryProducts.WalkCut.complexFrameMult_ofReal
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T18:39:57.589857+00:00
-- url     : https://prove2.me/theorems/201c403e-5b17-5f01-a2ad-789eba77acf0
-- title:
--   Walk Cut: complex Frame Mult of Real
-- statement:
--   Restriction to real arguments recovers the paper's end-value multiplier.
--
--   Source: https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Walks/WalkScalarCut.lean#L34-L37
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Walks/WalkScalarCut.lean#L34-L37

module
public import Mathlib.Analysis.Complex.CauchyIntegral
public import Mathlib.Analysis.Complex.RemovableSingularity
public import Definitions.hex_d7.hex_e6.Def_UnitaryProducts_Corrector_FrameMultiplier
public import Definitions.hex_2f.hex_86.Def_UnitaryProducts_Walks_LogHessian
public import Definitions.hex_5a.hex_ac.Def_UnitaryProducts_Walks_WalkScalarCut
set_option autoImplicit true
@[expose] public section
public section
open Complex Set Filter MeasureTheory Topology
open scoped Real
open UnitaryProducts.Corrector
noncomputable section
open UnitaryProducts UnitaryProducts.WalkCut

theorem UnitaryProducts.WalkCut.complexFrameMult_ofReal (x : ℝ) : complexFrameMult x = (frameMult x : ℂ) := by sorry
