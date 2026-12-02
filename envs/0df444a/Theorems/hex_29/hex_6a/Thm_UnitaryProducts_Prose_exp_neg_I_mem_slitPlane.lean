-- Prove2me | Theorems.hex_29.hex_6a.Thm_UnitaryProducts_Prose_exp_neg_I_mem_slitPlane
-- name    : UnitaryProducts.Prose.exp_neg_I_mem_slitPlane
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T20:28:14.564154+00:00
-- url     : https://prove2.me/theorems/296add8f-53ad-5919-ba3f-001efedff8a9
-- title:
--   Prose: exp neg I mem slit Plane
-- statement:
--   Section 4, the principal open turn maps into the slit plane.
--
--   Source: https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Prose/UnitStepsWalks.lean#L267-L276
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Prose/UnitStepsWalks.lean#L267-L276

module
public import Mathlib.Algebra.Order.Round
public import Definitions.hex_fc.hex_eb.Def_UnitaryProducts_Comparison_OneSize
public import Definitions.hex_42.hex_c6.Def_UnitaryProducts_Spectral_CircularBands
public import Definitions.hex_28.hex_7e.Def_UnitaryProducts_Prose_UnitStepsWalks
set_option autoImplicit true
@[expose] public section
public section
open Real Complex Set Filter MeasureTheory UnitaryProducts.Corrector
open scoped Topology Matrix.Norms.L2Operator
noncomputable section
open UnitaryProducts UnitaryProducts.Prose

theorem UnitaryProducts.Prose.exp_neg_I_mem_slitPlane {φ : ℝ} (hφ : φ ∈ Ioo (-π) π) :
    Complex.exp (-I * (φ : ℂ)) ∈ Complex.slitPlane := by sorry
