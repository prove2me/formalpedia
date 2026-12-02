-- Prove2me | Theorems.hex_25.hex_3d.Thm_UnitaryProducts_PaperProof_closedCellMultiplier_zero_limit
-- name    : UnitaryProducts.PaperProof.closedCellMultiplier_zero_limit
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T23:34:34.655162+00:00
-- url     : https://prove2.me/theorems/253db413-0e37-5942-9870-33a41671b255
-- title:
--   Paper Proof: closed Cell Multiplier zero limit
-- statement:
--   Section 4.1: the entire scalar corrector converges to its selected
--   zero-frequency solution, for every position in the cell and every input entry.
--
--   Source: https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/PaperProof/ClosedCellLimit.lean#L22-L71
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/PaperProof/ClosedCellLimit.lean#L22-L71

module
public import Definitions.hex_ae.hex_f5.Def_UnitaryProducts_PaperProof_ClosedCellCorrector
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Definitions.hex_b6.hex_92.Def_UnitaryProducts_PaperProof_ClosedCellLimit
set_option autoImplicit true
@[expose] public section
public section
open Complex Real Set Filter MeasureTheory
open UnitaryProducts.Corrector
open scoped Topology
noncomputable section
open UnitaryProducts UnitaryProducts.PaperProof

theorem UnitaryProducts.PaperProof.closedCellMultiplier_zero_limit (τ : ℝ) (a : ℂ) :
    Tendsto (fun x : ℝ ↦ closedCellMultiplier τ x * a) (𝓝[≠] 0)
      (𝓝 (((τ : ℂ) ^ 2 / 2 - 1 / 24) * a)) := by sorry
