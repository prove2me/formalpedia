-- Prove2me | Theorems.hex_03.hex_41.Thm_UnitaryProducts_Prose_log_product_rule_eq_sandwich
-- name    : UnitaryProducts.Prose.log_product_rule_eq_sandwich
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T20:31:20.456136+00:00
-- url     : https://prove2.me/theorems/0341e2fc-e305-5152-baf3-85ee84c3fc7a
-- title:
--   Prose: log product rule eq sandwich
-- statement:
--   Section 4, first-derivative integral: the unsimplified product rule equals the sandwich.
--
--   Source: https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Prose/UnitStepsWalks.lean#L96-L112
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Prose/UnitStepsWalks.lean#L96-L112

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

theorem UnitaryProducts.Prose.log_product_rule_eq_sandwich {A : Type*} [NormedRing A] [NormedAlgebra ℝ A]
    (V D : A) (u : ℝ) (hu : IsUnit (1 + u • (V - 1))) :
    D * walkLogResolvent V u + (V - 1) *
      (-u • (walkLogResolvent V u * D * walkLogResolvent V u)) =
      walkLogResolvent V u * D * walkLogResolvent V u := by sorry
