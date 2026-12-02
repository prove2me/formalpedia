-- Prove2me | Theorems.hex_1c.hex_78.Thm_UnitaryProducts_Prose_full_cell_clock_error
-- name    : UnitaryProducts.Prose.full_cell_clock_error
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T23:35:02.065408+00:00
-- url     : https://prove2.me/theorems/1c786fba-0c68-5076-b793-a46a8e633882
-- title:
--   Prose: full cell clock error
-- statement:
--   Section 5: inside an open centered cell, the clock error is the displacement
--   from the integer sample and changes sign under reflection in that sample.
--
--   Source: https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Prose/Discussion.lean#L25-L37
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Prose/Discussion.lean#L25-L37

module
public import Definitions.hex_77.hex_5e.Def_UnitaryProducts_Prose_FineSteps
public import Definitions.hex_73.hex_7e.Def_UnitaryProducts_Prose_UnitStepsCorrector
public import Definitions.hex_38.hex_a0.Def_UnitaryProducts_Prose_Discussion
set_option autoImplicit true
@[expose] public section
public section
open UnitaryProducts UnitaryProducts.Prose
open Paper.UnitStepsProse

theorem UnitaryProducts.Prose.full_cell_clock_error (j : ℤ) {t : ℝ} (ht : |t - (j : ℝ)| < 1 / 2) :
    t - (clock t : ℝ) = t - (j : ℝ) ∧
      (2 * (j : ℝ) - t) - (clock (2 * (j : ℝ) - t) : ℝ) =
        -(t - (clock t : ℝ)) := by sorry
