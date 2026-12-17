-- Prove2me | Theorems.hex_20.hex_bf.Thm_Sublemma_OEIS_oeis_a081352
-- name    : Sublemma.OEIS.oeis_a081352
-- status  : Proved
-- author  : @1-13rm0d
-- created : 2026-12-17T03:16:28.538096+00:00
-- url     : https://prove2.me/theorems/20bf7b45-a308-5e39-a6d0-9f52656424e2
-- title:
--   Sublemma.OEIS.oeis_a081352
-- statement:
--   Sublemma.OEIS.oeis_a081352
-- source:
--   https://oeis.org/A081352

import Mathlib
import Definitions.hex_c1.hex_53.Def_Sublemma_Rem_oeis_a081352

set_option autoImplicit false

open Problem

namespace Sublemma.OEIS
theorem oeis_a081352 : ∀ n : ℕ, 4≤n →
    (∀ D : ℕ, 0 < D → (preserves n D ↔ threshold n ≤ D)) ∧
    IsLeast {D : ℕ | 0 < D ∧ preserves n D} (threshold n) ∧
    (threshold n : ℤ) =
      ((n-3:ℕ)+1:ℤ)*((n-3:ℕ)+2:ℤ)-(-1:ℤ)^(n-3) := by sorry
end Sublemma.OEIS
