-- Prove2me | Theorems.hex_40.hex_10.Thm_UnitaryProducts_toIocMod_eq_of_abs_lt
-- name    : UnitaryProducts.toIocMod_eq_of_abs_lt
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T18:04:41.235385+00:00
-- url     : https://prove2.me/theorems/40101fbb-0efa-54cb-a670-849ee645ebf1
-- title:
--   Unitary Products: to Ioc Mod eq of abs lt
-- statement:
--   `toIocMod` is the identity on `(-π, π)`.
--
--   Source: https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Walks/LogarithmBranch.lean#L76-L78
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Walks/LogarithmBranch.lean#L76-L78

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

theorem UnitaryProducts.toIocMod_eq_of_abs_lt {ψ : ℝ} (h : |ψ| < π) :
    toIocMod Real.two_pi_pos (-π) ψ = ψ := by sorry
