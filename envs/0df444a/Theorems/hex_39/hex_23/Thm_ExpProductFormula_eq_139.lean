-- Prove2me | Theorems.hex_39.hex_23.Thm_ExpProductFormula_eq_139
-- name    : ExpProductFormula.eq_139
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T06:32:17.57927+00:00
-- url     : https://prove2.me/theorems/3923e788-5418-5a69-bebe-052873eb1d55
-- title:
--   Eq. (139): δ_{σᶻ}ⁿσˣ = 2ⁿiσʸ for odd n and 2ⁿσˣ for even n
-- statement:
--   For the Pauli matrices and $\delta_{\sigma^z}=[\sigma^z,\cdot\,]$: $\delta_{\sigma^z}^n\sigma^x=2^ni\sigma^y$ for odd $n$ and $2^n\sigma^x$ for even $n$, for every $n\ge0$ ((136)–(138) are $n=1,2,3$).
--
--   Differences from the source: none.
-- source:
--   Hatano and Suzuki, Finding Exponential Product Formulas of Higher Orders, arXiv:math-ph/0506007v1, Eq. (139), p. 17

import Mathlib
import Definitions.hex_4b.hex_80.Def_ExpProductFormula_Spin

set_option autoImplicit false

namespace ExpProductFormula

/-- Eq. (139) (arXiv:math-ph/0506007v1, p. 17). For the Pauli matrices and the inner derivation
`δ_{σᶻ} = [σᶻ, ·]`: `δ_{σᶻ}ⁿ σˣ = 2ⁿ i σʸ` for odd `n` and `2ⁿ σˣ` for even `n`
(Eqs. (136)–(138) are `n = 1, 2, 3`). -/
theorem eq_139 (n : ℕ) :
    (fun M : Matrix (Fin 2) (Fin 2) ℂ => sigmaZ * M - M * sigmaZ)^[n] sigmaX =
      if Odd n then ((2 : ℂ) ^ n * Complex.I) • sigmaY else ((2 : ℂ) ^ n) • sigmaX := by sorry

end ExpProductFormula
