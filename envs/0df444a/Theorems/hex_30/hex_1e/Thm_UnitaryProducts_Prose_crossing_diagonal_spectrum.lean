-- Prove2me | Theorems.hex_30.hex_1e.Thm_UnitaryProducts_Prose_crossing_diagonal_spectrum
-- name    : UnitaryProducts.Prose.crossing_diagonal_spectrum
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T23:34:59.994648+00:00
-- url     : https://prove2.me/theorems/301e60e6-b59b-5e1b-b075-c80875ee39f9
-- title:
--   Prose: crossing diagonal spectrum
-- statement:
--   Figure 1: two real eigenvalue branches can cross. The diagonal Hermitian
--   family has eigenvalues `s` and `-s`, meeting at zero and exchanging order.
--
--   Source: https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Prose/CellMotivation.lean#L24-L29
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Prose/CellMotivation.lean#L24-L29

module
public import Definitions.hex_ae.hex_f5.Def_UnitaryProducts_PaperProof_ClosedCellCorrector
public import Definitions.hex_5a.hex_ac.Def_UnitaryProducts_Walks_WalkScalarCut
public import Definitions.hex_16.hex_cb.Def_UnitaryProducts_Prose_CellMotivation
set_option autoImplicit true
@[expose] public section
public section
open Complex Real Set MeasureTheory
open scoped Matrix.Norms.L2Operator
noncomputable section
open UnitaryProducts UnitaryProducts.Prose
open UnitaryProducts.Paper UnitaryProducts.Paper.UnitStepsProse
variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ

theorem UnitaryProducts.Prose.crossing_diagonal_spectrum (s : ℝ) :
    spectrum ℂ (Matrix.diagonal (![(s : ℂ), -(s : ℂ)] : Fin 2 → ℂ)) =
      {(s : ℂ), -(s : ℂ)} := by sorry
