-- Prove2me | Theorems.hex_14.hex_1e.Thm_Sublemma_MO_mo_106892
-- name    : Sublemma.MO.mo_106892
-- status  : Proved
-- author  : @1-13rm0d
-- created : 2026-12-16T23:22:02.620768+00:00
-- url     : https://prove2.me/theorems/141ef650-3883-568c-bdec-8ef80fee8674
-- title:
--   Interval precedence as four endpoint inequalities
-- statement:
--   # Interval precedence as four endpoint inequalities
--   The question describes interval precedence by four coordinate comparisons.
--   For intervals with ordered real endpoints, these four comparisons are
--   equivalent to the right endpoint of the first being strictly before the
--   left endpoint of the second.
--
--   Source: https://mathoverflow.net/questions/106892
--   Formalization: AI-generated with Codex, submitted by @Genbox.
-- source:
--   https://mathoverflow.net/questions/106892

import Mathlib

set_option autoImplicit false

namespace Sublemma.MO
theorem mo_106892 : ∀ a b c d : ℝ, a ≤ b → c ≤ d →
    (b < c ↔ a < c ∧ a < d ∧ b < c ∧ b < d) := by sorry
end Sublemma.MO
