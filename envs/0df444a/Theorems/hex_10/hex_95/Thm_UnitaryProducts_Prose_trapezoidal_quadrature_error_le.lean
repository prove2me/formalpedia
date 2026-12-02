-- Prove2me | Theorems.hex_10.hex_95.Thm_UnitaryProducts_Prose_trapezoidal_quadrature_error_le
-- name    : UnitaryProducts.Prose.trapezoidal_quadrature_error_le
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T22:49:57.860292+00:00
-- url     : https://prove2.me/theorems/1095fc83-3948-50c0-bb1d-6d377f0f46d2
-- title:
--   Prose: trapezoidal quadrature error le
-- statement:
--   An affine rule integrates exactly; only the Taylor remainders remain in
--   the trapezoidal error. A uniform remainder bound suffices for its order.
--
--   Source: https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Prose/UnifiedQuadrature.lean#L194-L221
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Prose/UnifiedQuadrature.lean#L194-L221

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

theorem UnitaryProducts.Prose.trapezoidal_quadrature_error_le {f : ℝ → 𝕄} {D : 𝕄} {C : ℝ}
    (hi : IntervalIntegrable f volume 0 1)
    (hb : ∀ t ∈ Icc (0 : ℝ) 1, ‖f t - f 0 - t • D‖ ≤ C) :
    ‖(1 / 2 : ℝ) • (f 0 + f 1) - ∫ t in (0 : ℝ)..1, f t‖ ≤ 3 / 2 * C := by sorry
