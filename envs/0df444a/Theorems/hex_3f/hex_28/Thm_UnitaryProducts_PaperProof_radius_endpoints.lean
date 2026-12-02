-- Prove2me | Theorems.hex_3f.hex_28.Thm_UnitaryProducts_PaperProof_radius_endpoints
-- name    : UnitaryProducts.PaperProof.radius_endpoints
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T22:41:50.620246+00:00
-- url     : https://prove2.me/theorems/3f28c983-cb8c-5869-837e-99ebcb6b33cc
-- title:
--   Paper Proof: radius endpoints
-- statement:
--   The two endpoint radii in the last antiderivative evaluation are one.
--
--   Source: https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/PaperProof/ResolventQuadratures.lean#L27-L28
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/PaperProof/ResolventQuadratures.lean#L27-L28

module
public import Definitions.hex_3a.hex_f6.Def_UnitaryProducts_Prose_ChainSteps
public import Definitions.hex_1c.hex_ff.Def_UnitaryProducts_PaperProof_ResolventQuadratures
set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open Real Set MeasureTheory
open UnitaryProducts.Paper UnitaryProducts.Prose
open UnitaryProducts UnitaryProducts.PaperProof

theorem UnitaryProducts.PaperProof.radius_endpoints (w : ℝ) : radius w (-1) = 1 ∧ radius w 1 = 1 := by sorry
