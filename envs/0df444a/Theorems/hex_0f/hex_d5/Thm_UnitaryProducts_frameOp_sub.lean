-- Prove2me | Theorems.hex_0f.hex_d5.Thm_UnitaryProducts_frameOp_sub
-- name    : UnitaryProducts.frameOp_sub
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T18:11:43.160009+00:00
-- url     : https://prove2.me/theorems/0fd52e9c-31bb-5f19-ab00-3701291b1dba
-- title:
--   Unitary Products: frame Op sub
-- statement:
--   The multiplier is linear in its input.
--
--   Source: https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Corrector/FrameOperator.lean#L188-L190
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Corrector/FrameOperator.lean#L188-L190

module
public import Definitions.hex_52.hex_56.Def_UnitaryProducts_Corrector_IntegratedComparison
public import Definitions.hex_e1.hex_1c.Def_UnitaryProducts_Corrector_PartialFractions
public import Definitions.hex_80.hex_9e.Def_UnitaryProducts_Corrector_FrameOperator
set_option autoImplicit true
@[expose] public section
public section
open scoped BigOperators Matrix.Norms.L2Operator
open Real
noncomputable section
open UnitaryProducts
open UnitaryProducts.Corrector Complex Set MeasureTheory
variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ

theorem UnitaryProducts.frameOp_sub (h D E : 𝕄) :
    frameOp h (D - E) = frameOp h D - frameOp h E := by sorry
