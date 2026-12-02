-- Prove2me | Theorems.hex_23.hex_d3.Thm_UnitaryProducts_Paper_hasDerivAt_ofReal
-- name    : UnitaryProducts.Paper.hasDerivAt_ofReal
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T18:08:00.053298+00:00
-- url     : https://prove2.me/theorems/23d38daa-bb6f-55c9-8230-8d405a06f69e
-- title:
--   Paper: has Deriv At of Real
-- statement:
--   The real embedding `ℝ → ℂ` has derivative `1`.
--
--   Source: https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Corrector/ScalarEntrySolutions.lean#L28-L29
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Corrector/ScalarEntrySolutions.lean#L28-L29

module
public import Definitions.hex_24.hex_9d.Def_UnitaryProducts_Corrector_SeparatedFrameKernel
public import Definitions.hex_e0.hex_4f.Def_UnitaryProducts_Corrector_ScalarEntrySolutions
set_option autoImplicit true
@[expose] public section
public section
open Complex Real Filter Set MeasureTheory
open scoped Topology
noncomputable section
open UnitaryProducts UnitaryProducts.Paper

theorem UnitaryProducts.Paper.hasDerivAt_ofReal (τ : ℝ) : HasDerivAt (fun t : ℝ ↦ (t : ℂ)) 1 τ := by sorry
