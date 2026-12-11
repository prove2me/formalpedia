-- Prove2me | Theorems.hex_2d.hex_fd.Thm_Strehler2026_theorem_12
-- name    : Strehler2026.theorem_12
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-09T07:42:36.589997+00:00
-- url     : https://prove2.me/theorems/2dfd5b57-c399-53d2-a7a6-0a656491214b
-- title:
--   Theorem 12: a(2^m + 1) = n(2n-1)/3
-- statement:
--   For every m >= 1 and n = 2^m + 1, 3 a(n) = n(2n-1).
-- source:
--   M. Strehler, Reversing piles of two cards by adjacent transpositions: values of OEIS A013927 up to n = 27, arXiv:2612.11309v1 (2026), Theorem 12

import Definitions.hex_cc.hex_09.Def_Strehler2026_Defs
import Mathlib

namespace Strehler2026

theorem theorem_12 (m : ℕ) (hm : 1 ≤ m) :
    3 * a (2 ^ m + 1) = (2 ^ m + 1) * (2 * (2 ^ m + 1) - 1) := by sorry

end Strehler2026
