-- Prove2me | Theorems.hex_04.hex_a9.Thm_Dangalchev2026_thm14
-- name    : Dangalchev2026.thm14
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-09T19:39:31.654183+00:00
-- url     : https://prove2.me/theorems/04a91bfa-b8cd-5b7d-94a4-0be92b23568c
-- title:
--   Theorem 14: additional closeness of $C_n\bar C_n$ ($n\ge8$)
-- statement:
--   $A(C_n\bar C_n)=(9n^2+3n+14)/8$ for $n\ge8$.
-- source:
--   C. Dangalchev, Closeness of Complementary Prism Graphs, arXiv:2612.06989v1 (2026), Theorem 14

import Definitions.hex_9f.hex_60.Def_Dangalchev2026_Defs
import Mathlib

namespace Dangalchev2026

open SimpleGraph in
theorem thm14 (n : ℕ) (hn : 8 ≤ n) :
    additional (compPrism (cycleGraph n)) = (((9 * (n : ℚ) ^ 2 + 3 * n + 14) / 8 : ℚ) : WithBot ℚ) := by sorry

end Dangalchev2026
