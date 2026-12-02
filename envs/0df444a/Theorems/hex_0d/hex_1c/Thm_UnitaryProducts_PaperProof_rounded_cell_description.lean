-- Prove2me | Theorems.hex_0d.hex_1c.Thm_UnitaryProducts_PaperProof_rounded_cell_description
-- name    : UnitaryProducts.PaperProof.rounded_cell_description
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T23:02:50.812168+00:00
-- url     : https://prove2.me/theorems/0d1c1797-47d7-511f-9e8d-e48e0cf91a74
-- title:
--   Paper Proof: rounded cell description
-- statement:
--   Section 4.1: the exact preimage cell, restricted to the evolution interval,
--   and the constant Hamiltonian on that cell.
--
--   Source: https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/PaperProof/UniformCellGeometry.lean#L41-L51
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/PaperProof/UniformCellGeometry.lean#L41-L51

module
public import Definitions.hex_73.hex_7e.Def_UnitaryProducts_Prose_UnitStepsCorrector
public import Definitions.hex_83.hex_cd.Def_UnitaryProducts_PaperProof_UniformCellGeometry
set_option autoImplicit true
@[expose] public section
public section
open Set Real
open UnitaryProducts.Paper UnitaryProducts.Paper.UnitStepsProse
noncomputable section
open UnitaryProducts UnitaryProducts.PaperProof

theorem UnitaryProducts.PaperProof.rounded_cell_description {E : Type*} (H : ℝ → E) (T : ℝ) (j : ℤ) :
    clock ⁻¹' {j} ∩ Icc 0 T =
      {t : ℝ | -(1 / 2 : ℝ) ≤ t - j ∧ t - j < 1 / 2} ∩ Icc 0 T ∧
    ∀ t ∈ clock ⁻¹' {j} ∩ Icc 0 T, H ((clock t : ℝ) / T) = H ((j : ℝ) / T) := by sorry
