-- Prove2me | Theorems.hex_47.hex_04.Thm_UnitaryProducts_PaperProof_sum_Icc_one_eq_sum_range
-- name    : UnitaryProducts.PaperProof.sum_Icc_one_eq_sum_range
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T22:21:09.528178+00:00
-- url     : https://prove2.me/theorems/4704b9fc-3dec-54b1-a7bb-2e7393e7b519
-- title:
--   Paper Proof: sum Icc one eq sum range
-- statement:
--   Reindex the N jumps by their right sample, j = 1,...,N.
--
--   Source: https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/PaperProof/UniformCellGeometry.lean#L24-L27
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/PaperProof/UniformCellGeometry.lean#L24-L27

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

theorem UnitaryProducts.PaperProof.sum_Icc_one_eq_sum_range {E : Type*} [AddCommMonoid E] (f : ℕ → E) (N : ℕ) :
    ∑ j ∈ Finset.Icc 1 N, f j = ∑ k ∈ Finset.range N, f (k + 1) := by sorry
