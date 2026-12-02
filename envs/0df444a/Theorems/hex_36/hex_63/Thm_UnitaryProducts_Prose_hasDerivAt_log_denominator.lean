-- Prove2me | Theorems.hex_36.hex_63.Thm_UnitaryProducts_Prose_hasDerivAt_log_denominator
-- name    : UnitaryProducts.Prose.hasDerivAt_log_denominator
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T20:31:18.826019+00:00
-- url     : https://prove2.me/theorems/36638445-b2f2-5317-9b2e-0b7c20b45992
-- title:
--   Prose: has Deriv At log denominator
-- statement:
--   Section 4, derivative of the denominator immediately after the logarithm integral.
--
--   Source: https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Prose/UnitStepsWalks.lean#L80-L83
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Prose/UnitStepsWalks.lean#L80-L83

module
public import Mathlib.Algebra.Order.Round
public import Definitions.hex_fc.hex_eb.Def_UnitaryProducts_Comparison_OneSize
public import Definitions.hex_42.hex_c6.Def_UnitaryProducts_Spectral_CircularBands
public import Definitions.hex_28.hex_7e.Def_UnitaryProducts_Prose_UnitStepsWalks
set_option autoImplicit true
@[expose] public section
public section
open Real Complex Set Filter MeasureTheory UnitaryProducts.Corrector
open scoped Topology Matrix.Norms.L2Operator
noncomputable section
open UnitaryProducts UnitaryProducts.Prose

theorem UnitaryProducts.Prose.hasDerivAt_log_denominator {A : Type*} [NormedRing A] [NormedAlgebra ℝ A]
    {V : ℝ → A} {D : A} {s u : ℝ} (hV : HasDerivAt V D s) :
    HasDerivAt (fun r ↦ 1 + u • (V r - 1)) (u • D) s := by sorry
