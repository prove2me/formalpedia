-- Prove2me | Theorems.hex_30.hex_72.Thm_UnitaryProducts_Prose_full_cell_opposite_signs
-- name    : UnitaryProducts.Prose.full_cell_opposite_signs
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T23:35:02.258578+00:00
-- url     : https://prove2.me/theorems/30725b8d-6ca9-55e4-aba2-f850c3fae4ae
-- title:
--   Prose: full cell opposite signs
-- statement:
--   Section 5: every full centered cell contains both signs of the rounded-clock
--   error. The two quarter points lie strictly inside the cell; endpoint half-cells
--   are not asserted to contain both signs.
--
--   Source: https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Prose/Discussion.lean#L43-L61
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Prose/Discussion.lean#L43-L61

module
public import Definitions.hex_77.hex_5e.Def_UnitaryProducts_Prose_FineSteps
public import Definitions.hex_73.hex_7e.Def_UnitaryProducts_Prose_UnitStepsCorrector
public import Definitions.hex_38.hex_a0.Def_UnitaryProducts_Prose_Discussion
set_option autoImplicit true
@[expose] public section
public section
open UnitaryProducts UnitaryProducts.Prose
open Paper.UnitStepsProse

theorem UnitaryProducts.Prose.full_cell_opposite_signs (j : ℤ) :
    ∃ tMinus tPlus : ℝ,
      |tMinus - (j : ℝ)| < 1 / 2 ∧ |tPlus - (j : ℝ)| < 1 / 2 ∧
      tMinus - (clock tMinus : ℝ) < 0 ∧ 0 < tPlus - (clock tPlus : ℝ) := by sorry
