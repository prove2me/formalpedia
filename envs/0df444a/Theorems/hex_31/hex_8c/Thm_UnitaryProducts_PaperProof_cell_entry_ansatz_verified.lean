-- Prove2me | Theorems.hex_31.hex_8c.Thm_UnitaryProducts_PaperProof_cell_entry_ansatz_verified
-- name    : UnitaryProducts.PaperProof.cell_entry_ansatz_verified
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T22:29:14.52723+00:00
-- url     : https://prove2.me/theorems/318ce1ea-5747-499d-9678-8f81b8f723e7
-- title:
--   Paper Proof: cell entry ansatz verified
-- statement:
--   The guessed entry in Lemma A.1 solves the displayed differential equation
--   and has the two prescribed end values.
--
--   Source: https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/PaperProof/ClosedCellCorrector.lean#L117-L127
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/PaperProof/ClosedCellCorrector.lean#L117-L127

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

theorem UnitaryProducts.PaperProof.cell_entry_ansatz_verified {x : ℝ} (hx : |x| < 2 * π) (a : ℂ) :
    (∀ τ : ℝ, HasDerivAt (fun t ↦ closedCellMultiplier t x * a)
      ((τ : ℂ) * a - I * x * (closedCellMultiplier τ x * a)) τ) ∧
    closedCellMultiplier (-1 / 2) x * a = (frameMult x : ℂ) * a ∧
    closedCellMultiplier (1 / 2) x * a = (frameMult x : ℂ) * a := by sorry
