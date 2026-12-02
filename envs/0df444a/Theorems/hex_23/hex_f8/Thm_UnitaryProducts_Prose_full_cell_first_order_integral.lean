-- Prove2me | Theorems.hex_23.hex_f8.Thm_UnitaryProducts_Prose_full_cell_first_order_integral
-- name    : UnitaryProducts.Prose.full_cell_first_order_integral
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T23:35:15.409428+00:00
-- url     : https://prove2.me/theorems/23f84a7b-b2bf-5784-acf9-bf76962df30e
-- title:
--   Prose: full cell first order integral
-- statement:
--   Section 5: the first-order term has zero integral on the open full cell.
--   Removing the endpoints does not change the integral, and its matrix coefficient
--   is constant on the cell.
--
--   Source: https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Prose/Discussion.lean#L91-L100
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Prose/Discussion.lean#L91-L100

module
public import Definitions.hex_77.hex_5e.Def_UnitaryProducts_Prose_FineSteps
public import Definitions.hex_73.hex_7e.Def_UnitaryProducts_Prose_UnitStepsCorrector
public import Definitions.hex_38.hex_a0.Def_UnitaryProducts_Prose_Discussion
set_option autoImplicit true
@[expose] public section
public section
open UnitaryProducts UnitaryProducts.Prose
open Paper.UnitStepsProse MeasureTheory Set

theorem UnitaryProducts.Prose.full_cell_first_order_integral {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] (j : ℤ) (D : E) :
    (∫ t in Ioo ((j : ℝ) - 1 / 2) ((j : ℝ) + 1 / 2),
      (t - (clock t : ℝ)) • D) = 0 := by sorry
