-- Prove2me | Theorems.hex_00.hex_71.Thm_UnitaryProducts_conj_argBranch
-- name    : UnitaryProducts.conj_argBranch
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T18:04:41.147578+00:00
-- url     : https://prove2.me/theorems/00718253-6ec6-52e4-bfda-9b1bb8225822
-- title:
--   Unitary Products: conj arg Branch
-- statement:
--   `argBranch` is real-valued.
--
--   Source: https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Walks/LogarithmBranch.lean#L101-L102
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Walks/LogarithmBranch.lean#L101-L102

module
public import Definitions.hex_16.hex_a8.Def_UnitaryProducts_Walks_LogarithmDerivative
public import Definitions.hex_2b.hex_e1.Def_UnitaryProducts_Walks_LogarithmBranch
set_option autoImplicit true
@[expose] public section
public section
open UnitaryProducts
open scoped Matrix.Norms.L2Operator
open NormedSpace Complex Set Real UnitaryProducts.Corrector
attribute [local instance] matrixCStarAlgebra
variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ

theorem UnitaryProducts.conj_argBranch (α : ℝ) (z : ℂ) : (starRingEnd ℂ) (argBranch α z) = argBranch α z := by sorry
