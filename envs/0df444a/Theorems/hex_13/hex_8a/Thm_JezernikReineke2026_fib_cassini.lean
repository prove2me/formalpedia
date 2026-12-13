-- Prove2me | Theorems.hex_13.hex_8a.Thm_JezernikReineke2026_fib_cassini
-- name    : JezernikReineke2026.fib_cassini
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-13T14:59:18.216649+00:00
-- url     : https://prove2.me/theorems/138aa723-2b76-5ee4-8ea3-3f76f50affaf
-- title:
--   Section 3.4: Cassini's identity and the recursion for d = F_{2j}, r = F_{2j-2}
-- statement:
--   For j >= 1: d r - F_{2j-1}^2 = -1, F_{2j-1} + r = d, and d^2 + r^2 - 3 d r = 1.
-- source:
--   U. Jezernik and M. Reineke, Optimality of finite field dimension expanders, arXiv:2610.32394 (2026), Section 3.4, footnote

import Definitions.hex_9c.hex_c8.Def_JezernikReineke2026_Defs
import Mathlib

namespace JezernikReineke2026

open Module Filter Topology

theorem fib_cassini (j : ℕ) (hj : 1 ≤ j) :
    (Nat.fib (2 * j) : ℤ) * Nat.fib (2 * j - 2) - (Nat.fib (2 * j - 1) : ℤ) ^ 2 = -1 ∧
      Nat.fib (2 * j - 1) + Nat.fib (2 * j - 2) = Nat.fib (2 * j) ∧
      ((Nat.fib (2 * j) : ℤ) ^ 2 + (Nat.fib (2 * j - 2) : ℤ) ^ 2 -
        3 * Nat.fib (2 * j) * Nat.fib (2 * j - 2) = 1) := by
  sorry

end JezernikReineke2026
