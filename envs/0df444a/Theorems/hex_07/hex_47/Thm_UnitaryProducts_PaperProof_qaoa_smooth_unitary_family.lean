-- Prove2me | Theorems.hex_07.hex_47.Thm_UnitaryProducts_PaperProof_qaoa_smooth_unitary_family
-- name    : UnitaryProducts.PaperProof.qaoa_smooth_unitary_family
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T23:32:08.425159+00:00
-- url     : https://prove2.me/theorems/0747aec7-b0ad-5dd8-90b7-b65458d760dc
-- title:
--   Paper Proof: qaoa smooth unitary family
-- statement:
--   Section 6, QAOA: smooth angle schedules give a smooth unitary family of
--   layers. The free-arc hypothesis can therefore be supplied to the walk comparison.
--
--   Source: https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/PaperProof/ExamplesProse.lean#L22-L44
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/PaperProof/ExamplesProse.lean#L22-L44

module
public import Definitions.hex_61.hex_d2.Def_UnitaryProducts_PaperProof_PropJumps
public import Definitions.hex_52.hex_c1.Def_UnitaryProducts_Prose_UnifiedQuadrature
public import Definitions.hex_5f.hex_d7.Def_UnitaryProducts_PaperProof_ExamplesProse
set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open scoped Matrix.Norms.L2Operator
open Set
open UnitaryProducts UnitaryProducts.Paper
open UnitaryProducts UnitaryProducts.PaperProof
variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ

theorem UnitaryProducts.PaperProof.qaoa_smooth_unitary_family (B C : 𝕄) (hB : B.IsHermitian) (hC : C.IsHermitian)
    (β γ : ℝ → ℝ) (hβ : ContDiffOn ℝ 2 β (Icc (0 : ℝ) 1))
    (hγ : ContDiffOn ℝ 2 γ (Icc (0 : ℝ) 1)) :
    ContDiffOn ℝ 2 (fun s ↦ evol ((β s) • B) 1 * evol ((γ s) • C) 1)
      (Icc (0 : ℝ) 1) ∧
    ∀ s : ℝ, evol ((β s) • B) 1 * evol ((γ s) • C) 1 ∈ unitary 𝕄 := by sorry
