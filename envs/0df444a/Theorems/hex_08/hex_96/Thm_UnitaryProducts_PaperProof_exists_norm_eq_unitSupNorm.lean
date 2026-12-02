-- Prove2me | Theorems.hex_08.hex_96.Thm_UnitaryProducts_PaperProof_exists_norm_eq_unitSupNorm
-- name    : UnitaryProducts.PaperProof.exists_norm_eq_unitSupNorm
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T22:24:25.050662+00:00
-- url     : https://prove2.me/theorems/08960adb-d24d-5ab2-a298-d69e31a2166f
-- title:
--   Paper Proof: exists norm eq unit Sup Norm
-- statement:
--   A continuous norm on `[0, 1]` attains the supremum used in the paper.
--
--   Source: https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/PaperProof/ThmUnitStepsMax.lean#L35-L43
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/PaperProof/ThmUnitStepsMax.lean#L35-L43

module
public import Definitions.hex_4d.hex_8f.Def_UnitaryProducts_Comparison_UnitSteps
public import Definitions.hex_e3.hex_20.Def_UnitaryProducts_Prose_Introduction
public import Definitions.hex_b7.hex_ff.Def_UnitaryProducts_PaperProof_ThmUnitStepsMax
set_option autoImplicit true
@[expose] public section
public section
open scoped BigOperators Matrix.Norms.L2Operator Topology
open Complex Set Real MeasureTheory Matrix Filter
open UnitaryProducts UnitaryProducts.Corrector UnitaryProducts.Dressed
open UnitaryProducts.Paper
noncomputable section
open UnitaryProducts UnitaryProducts.PaperProof
variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ

theorem UnitaryProducts.PaperProof.exists_norm_eq_unitSupNorm {E : Type*} [NormedAddCommGroup E]
    {F : ℝ → E} (hc : ContinuousOn F (Icc (0 : ℝ) 1)) :
    ∃ s ∈ Icc (0 : ℝ) 1, ‖F s‖ = unitSupNorm F := by sorry
