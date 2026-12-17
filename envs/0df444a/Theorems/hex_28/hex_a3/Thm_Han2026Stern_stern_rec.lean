-- Prove2me | Theorems.hex_28.hex_a3.Thm_Han2026Stern_stern_rec
-- name    : Han2026Stern.stern_rec
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-17T07:24:33.234481+00:00
-- url     : https://prove2.me/theorems/28a374cf-f780-5087-a1bb-0fac87da334b
-- title:
--   Stern's recursion: s(0) = 0, s(1) = 1, s(2n) = s(n), s(2n+1) = s(n) + s(n+1)
-- statement:
--   The defined sequence satisfies s(0) = 0, s(1) = 1 and, for n >= 1, s(2n) = s(n) and s(2n+1) = s(n) + s(n+1).
-- source:
--   G.-N. Han, Nonvanishing of the Hankel determinants of Stern's diatomic sequence, arXiv:2612.26228 (2026), Section 1, definition of Stern's sequence

import Definitions.hex_84.hex_07.Def_Han2026Stern_Defs
import Mathlib

namespace Han2026Stern

open Polynomial

theorem stern_rec :
    stern 0 = 0 ∧ stern 1 = 1 ∧
      ∀ n : ℕ, 1 ≤ n → stern (2 * n) = stern n ∧ stern (2 * n + 1) = stern n + stern (n + 1) := by
  sorry

end Han2026Stern
