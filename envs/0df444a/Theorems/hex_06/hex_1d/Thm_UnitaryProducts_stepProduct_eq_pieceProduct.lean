-- Prove2me | Theorems.hex_06.hex_1d.Thm_UnitaryProducts_stepProduct_eq_pieceProduct
-- name    : UnitaryProducts.stepProduct_eq_pieceProduct
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T18:05:30.1612+00:00
-- url     : https://prove2.me/theorems/061d1a57-8252-5d59-9f9f-39a6261d439b
-- title:
--   Unitary Products: step Product eq piece Product
-- statement:
--   If $e^{-iG(j/N)} = W(j/N)$ for $j < N$, the sampled product of the walk $W$ is the unit-step
--   product of $G$ (the piecewise-constant evolution product of its samples). The proof of
--   the walk comparison uses it with $G = \Lambda$.
--
--   Source: https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Walks/Logarithm.lean#L43-L49
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Walks/Logarithm.lean#L43-L49

module
public import Definitions.hex_2b.hex_e1.Def_UnitaryProducts_Walks_LogarithmBranch
public import Definitions.hex_d8.hex_ac.Def_UnitaryProducts_Walks_Logarithm
set_option autoImplicit true
@[expose] public section
public section
open scoped Matrix.Norms.L2Operator
open NormedSpace Complex Set Real
open UnitaryProducts
open UnitaryProducts.Corrector
variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ

theorem UnitaryProducts.stepProduct_eq_pieceProduct {W G : ℝ → 𝕄} {N : ℕ}
    (h : ∀ j : ℕ, j < N → evol (G (j / N)) 1 = W (j / N)) :
    ∀ n ≤ N, stepProduct W N n = pieceProduct (fun _ ↦ 1) (fun j ↦ G (j / N)) n := by sorry
