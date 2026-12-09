-- Prove2me | Theorems.hex_3b.hex_4e.Thm_Strehler2026_potential_values
-- name    : Strehler2026.potential_values
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-09T07:39:04.274065+00:00
-- url     : https://prove2.me/theorems/3b4e8219-6c09-5a83-ba63-73ce09ee4ecb
-- title:
--   Definition 1: Psi(start) = n(n-1) and Psi(goal) = -n(n-1)
-- statement:
--   The potential of the start position is n(n-1) and that of the goal is -n(n-1).
-- source:
--   M. Strehler, Reversing piles of two cards by adjacent transpositions: values of OEIS A013927 up to n = 27, arXiv:2612.11309v1 (2026), Definition 1

import Definitions.hex_cc.hex_09.Def_Strehler2026_Defs
import Mathlib

namespace Strehler2026

theorem potential_values (n : ℕ) :
    Psi (start n) = n * ((n : ℚ) - 1) ∧ Psi (goal n) = -(n * ((n : ℚ) - 1)) := by sorry

end Strehler2026
