-- Prove2me | Theorems.hex_3e.hex_31.Thm_UnitaryProducts_Prose_left_quadrature_error_le
-- name    : UnitaryProducts.Prose.left_quadrature_error_le
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T22:49:56.054766+00:00
-- url     : https://prove2.me/theorems/3e313977-6577-5cf1-bfd9-0ada5ff97d17
-- title:
--   Prose: left quadrature error le
-- statement:
--   A left-endpoint rule on a unit cell has error bounded by the variation
--   of the integrand from its left endpoint.
--
--   Source: https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Prose/UnifiedQuadrature.lean#L183-L190
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Prose/UnifiedQuadrature.lean#L183-L190

module
public import Definitions.hex_6f.hex_41.Def_UnitaryProducts_Prose_SharpnessExpansion
public import Definitions.hex_16.hex_a8.Def_UnitaryProducts_Walks_LogarithmDerivative
public import Definitions.hex_52.hex_c1.Def_UnitaryProducts_Prose_UnifiedQuadrature
set_option autoImplicit true
@[expose] public section
public section
open scoped BigOperators Matrix.Norms.L2Operator Topology
open Complex Real Set Matrix Filter MeasureTheory NormedSpace
open UnitaryProducts UnitaryProducts.Paper
noncomputable section
open UnitaryProducts UnitaryProducts.Prose
variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ

theorem UnitaryProducts.Prose.left_quadrature_error_le {f : ℝ → 𝕄} {C : ℝ}
    (hi : IntervalIntegrable f volume 0 1)
    (hb : ∀ t ∈ Icc (0 : ℝ) 1, ‖f t - f 0‖ ≤ C) :
    ‖f 0 - ∫ t in (0 : ℝ)..1, f t‖ ≤ C := by sorry
