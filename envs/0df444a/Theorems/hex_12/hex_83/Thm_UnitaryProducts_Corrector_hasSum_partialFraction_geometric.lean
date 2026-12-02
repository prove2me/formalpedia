-- Prove2me | Theorems.hex_12.hex_83.Thm_UnitaryProducts_Corrector_hasSum_partialFraction_geometric
-- name    : UnitaryProducts.Corrector.hasSum_partialFraction_geometric
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T15:03:15.571797+00:00
-- url     : https://prove2.me/theorems/1283c359-0f47-5210-807e-20f3d2b64b05
-- title:
--   Corrector: has Sum partial Fraction geometric
-- statement:
--   Each summand has the geometric expansion used in Appendix A.
--
--   Source: https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Corrector/PartialFractions.lean#L51-L67
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Corrector/PartialFractions.lean#L51-L67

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

theorem UnitaryProducts.Corrector.hasSum_partialFraction_geometric {x b : ℝ} (hb : 0 < b) (hx : |x| < b) :
    HasSum (fun k : ℕ ↦ 2 / b ^ (2 * k + 2) * x ^ (2 * k))
      (2 / (b ^ 2 - x ^ 2)) := by sorry
