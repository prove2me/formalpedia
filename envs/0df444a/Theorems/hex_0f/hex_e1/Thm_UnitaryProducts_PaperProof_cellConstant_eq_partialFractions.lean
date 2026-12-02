-- Prove2me | Theorems.hex_0f.hex_e1.Thm_UnitaryProducts_PaperProof_cellConstant_eq_partialFractions
-- name    : UnitaryProducts.PaperProof.cellConstant_eq_partialFractions
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T22:21:44.876885+00:00
-- url     : https://prove2.me/theorems/0fe12eee-4fd3-5b02-abb5-7571521d7fcd
-- title:
--   Paper Proof: cell Constant eq partial Fractions
-- statement:
--   The cosecant partial fractions in Lemma A.1, including the removable value at zero.
--   The cotangent half-angle identity identifies the scalar value; summing the
--   alternating coefficients gives the cosecant pole sum.
--
--   Source: https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/PaperProof/ClosedCellCorrector.lean#L193-L205
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/PaperProof/ClosedCellCorrector.lean#L193-L205

module
public import Definitions.hex_9b.hex_4a.Def_UnitaryProducts_PaperProof_FactAdjoint
public import Definitions.hex_e3.hex_20.Def_UnitaryProducts_Prose_Introduction
public import Definitions.hex_be.hex_45.Def_UnitaryProducts_PaperProof_ExponentialDefinitions
public import Definitions.hex_03.hex_29.Def_UnitaryProducts_Corrector_SineBounds
public import Definitions.hex_91.hex_d2.Def_UnitaryProducts_Corrector_PartialFractionMultiplier
public import Definitions.hex_ae.hex_f5.Def_UnitaryProducts_PaperProof_ClosedCellCorrector
set_option autoImplicit true
@[expose] public section
public section
open scoped BigOperators Matrix.Norms.L2Operator Topology
open Complex Set Real MeasureTheory Matrix Filter
open UnitaryProducts UnitaryProducts.Corrector UnitaryProducts.Dressed
open UnitaryProducts.Paper UnitaryProducts.Paper.UnitStepsProse
noncomputable section
open UnitaryProducts UnitaryProducts.PaperProof
variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ

theorem UnitaryProducts.PaperProof.cellConstant_eq_partialFractions {x : ℝ} (hx : |x| < 2 * π) :
    cellConstant x = ∑' m : ℕ, (-1 : ℝ) ^ m *
      (2 / (4 * π ^ 2 * (m + 1 : ℝ) ^ 2 - x ^ 2)) := by sorry
