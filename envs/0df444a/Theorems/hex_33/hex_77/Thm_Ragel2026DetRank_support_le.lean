-- Prove2me | Theorems.hex_33.hex_77.Thm_Ragel2026DetRank_support_le
-- name    : Ragel2026DetRank.support_le
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-13T15:07:48.748006+00:00
-- url     : https://prove2.me/theorems/3377c492-97c7-527c-b118-24954409a7b1
-- title:
--   Inequality (5)
-- statement:
--   For n >= 3 and nonzero functionals l_r, 2^n |A(T)| / |GL_n(F_2)| <= 1 + n/D_1 + C(n,2)/D_2 + (2^n - 1 - n - C(n,2))/D_3.
-- source:
--   I. Ragel, The Tensor Rank of the n x n Determinant over F_2 is 2^n - n, arXiv:2612.14642 (2026), Eq. (5)

import Definitions.hex_84.hex_a9.Def_Ragel2026DetRank_Defs
import Mathlib

namespace Ragel2026DetRank

open Finset Module
open scoped TensorProduct

theorem support_le {n : ℕ} (hn : 3 ≤ n) (l : Fin n → Dual (ZMod 2) (Fin n → ZMod 2))
    (hl : ∀ r, l r ≠ 0) :
    2 ^ n * ((glSupport (⨂ₜ[ZMod 2] r : Fin n, l r)).card : ℚ) /
        Fintype.card (GL (Fin n) (ZMod 2)) ≤
      1 + n / D n 1 + (n.choose 2 : ℚ) / D n 2 +
        (2 ^ n - 1 - n - (n.choose 2 : ℚ)) / D n 3 := by
  sorry

end Ragel2026DetRank
