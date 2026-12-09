-- Prove2me | Theorems.hex_0d.hex_16.Thm_Strehler2026_lower_bound
-- name    : Strehler2026.lower_bound
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-09T07:39:57.875108+00:00
-- url     : https://prove2.me/theorems/0d16194f-ec8a-5fa5-a7e0-64766249aa73
-- title:
--   Theorem 3: every solution has at least n(2n-1)/3 moves
-- statement:
--   For n >= 2, if the goal is reached from the start in k moves then n(2n-1) <= 3k.
-- source:
--   M. Strehler, Reversing piles of two cards by adjacent transpositions: values of OEIS A013927 up to n = 27, arXiv:2612.11309v1 (2026), Theorem 3

import Definitions.hex_cc.hex_09.Def_Strehler2026_Defs
import Mathlib

namespace Strehler2026

theorem lower_bound (n k : ℕ) (hn : 2 ≤ n) (h : ReachIn k (start n) (goal n)) :
    n * (2 * n - 1) ≤ 3 * k := by sorry

end Strehler2026
