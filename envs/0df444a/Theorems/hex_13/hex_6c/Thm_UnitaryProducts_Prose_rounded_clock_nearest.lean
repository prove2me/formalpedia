-- Prove2me | Theorems.hex_13.hex_6c.Thm_UnitaryProducts_Prose_rounded_clock_nearest
-- name    : UnitaryProducts.Prose.rounded_clock_nearest
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T20:37:18.976554+00:00
-- url     : https://prove2.me/theorems/136cfa5d-d39e-5d2f-920e-a4ec5de97ccf
-- title:
--   Prose: rounded clock nearest
-- statement:
--   Section 5, nearest-sample characterization of the rounded clock, including ties.
--
--   Source: https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Prose/UnitStepsWalks.lean#L310-L312
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Prose/UnitStepsWalks.lean#L310-L312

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

theorem UnitaryProducts.Prose.rounded_clock_nearest (x : ℝ) (j : ℤ) :
    |x - (⌊x + 1 / 2⌋ : ℤ)| ≤ |x - j| := by sorry
