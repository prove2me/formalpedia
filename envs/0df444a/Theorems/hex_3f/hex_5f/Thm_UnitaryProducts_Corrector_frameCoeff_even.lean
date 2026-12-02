-- Prove2me | Theorems.hex_3f.hex_5f.Thm_UnitaryProducts_Corrector_frameCoeff_even
-- name    : UnitaryProducts.Corrector.frameCoeff_even
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T15:02:51.544861+00:00
-- url     : https://prove2.me/theorems/3f5fcb09-cde4-5ce4-aec2-ff323bdbff1e
-- title:
--   Corrector: frame Coeff even
-- statement:
--   The even-indexed coefficients have their partial-fraction form.
--
--   Source: https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Corrector/PartialFractions.lean#L43-L44
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Corrector/PartialFractions.lean#L43-L44

module
public import Mathlib
public import Definitions.hex_e1.hex_1c.Def_UnitaryProducts_Corrector_PartialFractions
set_option autoImplicit true
@[expose] public section
public section
open Real
open scoped BigOperators
noncomputable section
open UnitaryProducts UnitaryProducts.Corrector

theorem UnitaryProducts.Corrector.frameCoeff_even (k : ℕ) : frameCoeff (2 * k) = frameEvenCoeff k := by sorry
