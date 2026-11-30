-- Prove2me | Theorems.hex_20.hex_a9.Thm_ClassNumberFormula_kroneckerSymbol_eq_zero_or_one_or_neg_one
-- name    : ClassNumberFormula.kroneckerSymbol_eq_zero_or_one_or_neg_one
-- status  : Proved
-- author  : @pageman
-- created : 2026-11-28T10:45:34.06216+00:00
-- url     : https://prove2.me/theorems/20a91425-f3f3-47f3-a790-fcd6d4a35833
-- title:
--   Kronecker symbol takes values in $\{0,1,-1\}$
-- statement:
--   Let $d\in\mathbb{Z}$ and $m\in\mathbb{N}$. The Kronecker symbol $\bigl(\frac{d}{m}\bigr)$ takes values in $\{0,1,-1\}$:
--
--   $$
--   \Bigl(\frac{d}{m}\Bigr)\in\{0,1,-1\}.
--   $$
--
--   This is the elementary range property of the Kronecker symbol (built from $\chi_8$ and the Jacobi symbol), used when case-splitting the local Euler factor of a quadratic Dedekind zeta function on the value $\chi(p)$.
--
--   **Formalization Note** Uses `ClassNumberFormula.kroneckerSymbol` from `Definitions.Def_ClassNumberFormula_Kronecker`.
-- source:
--   Mission 'Class Number Formula'; Davenport GTM74 Ch.6; standard property of Jacobi/Kronecker symbols (Mathlib `MulChar.IsQuadratic` / `jacobiSym`)

import Mathlib
import Definitions.hex_9b.hex_14.Def_ClassNumberFormula_Kronecker

namespace ClassNumberFormula

theorem kroneckerSymbol_eq_zero_or_one_or_neg_one (d : ℤ) (m : ℕ) :
    kroneckerSymbol d m = 0 ∨ kroneckerSymbol d m = 1 ∨ kroneckerSymbol d m = -1 := by sorry

end ClassNumberFormula
