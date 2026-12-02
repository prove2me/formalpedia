-- Prove2me | Theorems.hex_31.hex_0b.Thm_UnitaryProducts_exp_mul_I_mul_exp
-- name    : UnitaryProducts.exp_mul_I_mul_exp
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T18:04:40.425945+00:00
-- url     : https://prove2.me/theorems/310bb633-fe33-59c5-a437-ba52737b4b1c
-- title:
--   Unitary Products: exp mul I mul exp
-- statement:
--   $e^{i\theta}e^{-i\alpha} = e^{i(\theta - \alpha)}$.
--
--   Source: https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Walks/LogarithmBranch.lean#L81-L84
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Walks/LogarithmBranch.lean#L81-L84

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

theorem UnitaryProducts.exp_mul_I_mul_exp {α θ : ℝ} :
    Complex.exp ((θ : ℂ) * I) * Complex.exp (-(α : ℝ) * I)
      = Complex.exp (((θ - α : ℝ) : ℂ) * I) := by sorry
