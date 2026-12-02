-- Prove2me | Theorems.hex_2d.hex_f3.Thm_UnitaryProducts_PaperProof_integral_rounded_clock
-- name    : UnitaryProducts.PaperProof.integral_rounded_clock
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T22:43:55.125511+00:00
-- url     : https://prove2.me/theorems/2df3acb2-fbe8-58c3-9452-0876e4129336
-- title:
--   Paper Proof: integral rounded clock
-- statement:
--   Equation (4.2): the rounded and ordinary clocks have the same integral
--   at an integer endpoint, which is precisely the phase cancellation under centering.
--
--   Source: https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/PaperProof/CenteredUnitSteps.lean#L353-L367
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/PaperProof/CenteredUnitSteps.lean#L353-L367

module
public import Definitions.hex_6b.hex_d6.Def_UnitaryProducts_Paper_Vocabulary
public import Definitions.hex_89.hex_0e.Def_UnitaryProducts_PaperProof_UniformTruncation
public import Definitions.hex_b7.hex_ff.Def_UnitaryProducts_PaperProof_ThmUnitStepsMax
public import Definitions.hex_0d.hex_82.Def_UnitaryProducts_PaperProof_WalkCutFormula
public import Definitions.hex_a6.hex_09.Def_UnitaryProducts_PaperProof_RotatingFrame
public import Definitions.hex_77.hex_5e.Def_UnitaryProducts_Prose_FineSteps
public import Definitions.hex_69.hex_b7.Def_UnitaryProducts_PaperProof_CenteredUnitSteps
set_option autoImplicit true
@[expose] public section
public section
open scoped BigOperators Matrix.Norms.L2Operator Topology
open Complex Set Real MeasureTheory Matrix Filter
open UnitaryProducts UnitaryProducts.Corrector UnitaryProducts.Paper
open UnitaryProducts.Paper.UnitStepsProse
noncomputable section
open UnitaryProducts UnitaryProducts.PaperProof
variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ

theorem UnitaryProducts.PaperProof.integral_rounded_clock (T : ℕ) :
    (∫ x in (0 : ℝ)..(T : ℝ), (UnitStepsProse.clock x : ℝ)) = (T : ℝ) ^ 2 / 2 := by sorry
