-- Prove2me | Theorems.hex_3f.hex_b0.Thm_UnitaryProducts_Corrector_frameCoeff_series_eq_cot
-- name    : UnitaryProducts.Corrector.frameCoeff_series_eq_cot
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T15:08:49.409967+00:00
-- url     : https://prove2.me/theorems/3fb03d05-923a-5463-8748-0f5d0059b340
-- title:
--   Corrector: frame Coeff series eq cot
-- statement:
--   The cotangent formula follows from its partial fractions and the positive series.
--
--   Source: https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Corrector/PartialFractions.lean#L390-L405
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Corrector/PartialFractions.lean#L390-L405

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

theorem UnitaryProducts.Corrector.frameCoeff_series_eq_cot {x : ℝ} (hx0 : x ≠ 0) (hx : |x| < 2 * π) :
    (∑' n : ℕ, frameCoeff n * x ^ n) = (1 - (x / 2) * Real.cot (x / 2)) / x ^ 2 := by sorry
