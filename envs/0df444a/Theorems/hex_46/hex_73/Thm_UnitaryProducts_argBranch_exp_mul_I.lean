-- Prove2me | Theorems.hex_46.hex_73.Thm_UnitaryProducts_argBranch_exp_mul_I
-- name    : UnitaryProducts.argBranch_exp_mul_I
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T18:04:40.54223+00:00
-- url     : https://prove2.me/theorems/467378e2-e590-5b11-9903-cbf2905d0096
-- title:
--   Unitary Products: arg Branch exp mul I
-- statement:
--   `argBranch α` $(e^{i\theta}) = -\theta$ when $|\theta - \alpha| < \pi$.
--
--   Source: https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Walks/LogarithmBranch.lean#L95-L98
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Walks/LogarithmBranch.lean#L95-L98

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

theorem UnitaryProducts.argBranch_exp_mul_I {α θ : ℝ} (h : |θ - α| < π) :
    argBranch α (Complex.exp ((θ : ℂ) * I)) = -(θ : ℂ) := by sorry
