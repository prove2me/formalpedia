-- Prove2me | Theorems.hex_08.hex_70.Thm_UnitaryProducts_variationGauge_mono_bounded
-- name    : UnitaryProducts.variationGauge_mono_bounded
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T18:10:45.654339+00:00
-- url     : https://prove2.me/theorems/08700ebe-2a5a-5ef8-b3eb-b2e79e8ed964
-- title:
--   Unitary Products: variation Gauge mono bounded
-- statement:
--   Section 3.2: cumulative finite variation is nondecreasing and bounded by its endpoint
--   values on the closed interval.
--
--   Source: https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Approximation/VariationRegulated.lean#L54-L60
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Approximation/VariationRegulated.lean#L54-L60

module
public import Definitions.hex_04.hex_68.Def_UnitaryProducts_Approximation_VariationMain
public import Definitions.hex_3f.hex_1f.Def_UnitaryProducts_Approximation_VariationRegulated
set_option autoImplicit true
@[expose] public section
public section
open UnitaryProducts
open Set Filter
open scoped Topology Matrix.Norms.L2Operator
variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ

theorem UnitaryProducts.variationGauge_mono_bounded {H : ℝ → 𝕄} {a b : ℝ}
    (hH : BoundedVariationOn H (Icc a b)) :
    MonotoneOn (variationGauge H a) (Icc a b) ∧
      ∀ s ∈ Icc a b, variationGauge H a a ≤ variationGauge H a s ∧
        variationGauge H a s ≤ variationGauge H a b := by sorry
