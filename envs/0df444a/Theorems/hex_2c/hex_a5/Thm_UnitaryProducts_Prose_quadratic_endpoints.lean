-- Prove2me | Theorems.hex_2c.hex_a5.Thm_UnitaryProducts_Prose_quadratic_endpoints
-- name    : UnitaryProducts.Prose.quadratic_endpoints
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T22:32:14.90397+00:00
-- url     : https://prove2.me/theorems/2ca5742a-3fae-54cc-887b-f52833f5c101
-- title:
--   Prose: quadratic endpoints
-- statement:
--   Section 4, quadratic example: the two endpoint Hamiltonians are zero and `Z`.
--
--   Source: https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Prose/ChainSteps.lean#L92-L94
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Prose/ChainSteps.lean#L92-L94

module
public import Definitions.hex_3e.hex_52.Def_UnitaryProducts_Prose_LocalSteps
public import Definitions.hex_28.hex_7e.Def_UnitaryProducts_Prose_UnitStepsWalks
public import Definitions.hex_f5.hex_7d.Def_UnitaryProducts_Prose_RoundedClockQuarter
public import Definitions.hex_3a.hex_f6.Def_UnitaryProducts_Prose_ChainSteps
set_option autoImplicit true
@[expose] public section
public section
open Real Set Filter MeasureTheory
open UnitaryProducts.Corrector UnitaryProducts.Paper
open UnitaryProducts.Paper.UnitStepsProse
open scoped Topology Matrix.Norms.L2Operator
noncomputable section
open UnitaryProducts UnitaryProducts.Prose

theorem UnitaryProducts.Prose.quadratic_endpoints :
    sharpFamily 0 = 0 ∧ sharpFamily 1 = Matrix.diagonal ![(1 : ℂ), -1] := by sorry
