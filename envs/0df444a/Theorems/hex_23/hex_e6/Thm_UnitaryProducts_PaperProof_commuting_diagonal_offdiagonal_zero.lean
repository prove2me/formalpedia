-- Prove2me | Theorems.hex_23.hex_e6.Thm_UnitaryProducts_PaperProof_commuting_diagonal_offdiagonal_zero
-- name    : UnitaryProducts.PaperProof.commuting_diagonal_offdiagonal_zero
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T23:32:17.829947+00:00
-- url     : https://prove2.me/theorems/23e69771-5084-5435-a8ee-988233c70ebe
-- title:
--   Paper Proof: commuting diagonal offdiagonal zero
-- statement:
--   Section 6, the resonance question, in an eigenbasis: commutation kills
--   all entries between distinct eigenvalues, including nonzero resonances.
--
--   Source: https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/PaperProof/ExamplesProse.lean#L65-L72
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/PaperProof/ExamplesProse.lean#L65-L72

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

theorem UnitaryProducts.PaperProof.commuting_diagonal_offdiagonal_zero (eig : Fin d → ℂ) (A : 𝕄)
    (hcomm : Commute (Matrix.diagonal eig) A) {p q : Fin d} (hne : eig p ≠ eig q) :
    A p q = 0 := by sorry
