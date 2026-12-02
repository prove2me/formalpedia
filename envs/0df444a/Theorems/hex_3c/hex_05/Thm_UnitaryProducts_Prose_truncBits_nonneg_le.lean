-- Prove2me | Theorems.hex_3c.hex_05.Thm_UnitaryProducts_Prose_truncBits_nonneg_le
-- name    : UnitaryProducts.Prose.truncBits_nonneg_le
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T22:40:52.248588+00:00
-- url     : https://prove2.me/theorems/3c05c107-efd4-5a6e-9a58-d63cc6afcaac
-- title:
--   Prose: trunc Bits nonneg le
-- statement:
--   Section 3, proof of Example 3.2: rounding a nonnegative scalar toward zero stays between
--   zero and that scalar.
--
--   Source: https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Prose/FineSteps.lean#L44-L49
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Prose/FineSteps.lean#L44-L49

module
public import Definitions.hex_a7.hex_60.Def_UnitaryProducts_Paper_OneVariable
public import Definitions.hex_26.hex_5d.Def_UnitaryProducts_Approximation_JRSComparison
public import Definitions.hex_77.hex_5e.Def_UnitaryProducts_Prose_FineSteps
set_option autoImplicit true
@[expose] public section
public section
open scoped Matrix.Norms.L2Operator Topology ENNReal
open Set MeasureTheory Filter
open UnitaryProducts UnitaryProducts.Prose

theorem UnitaryProducts.Prose.truncBits_nonneg_le (k : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    0 ≤ truncBits k x ∧ truncBits k x ≤ x := by sorry
