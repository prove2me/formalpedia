-- Prove2me | Theorems.hex_21.hex_73.Thm_Dangalchev2026_thm8
-- name    : Dangalchev2026.thm8
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-09T19:37:00.153914+00:00
-- url     : https://prove2.me/theorems/2173e34e-ec0e-5f49-9719-477ddbba9684
-- title:
--   Theorem 8: additional closeness of $S_n\bar S_n$
-- statement:
--   $A(S_n\bar S_n)=(5n^2-n+2)/4$ for $n\ge3$.
-- source:
--   C. Dangalchev, Closeness of Complementary Prism Graphs, arXiv:2612.06989v1 (2026), Theorem 8

import Definitions.hex_9f.hex_60.Def_Dangalchev2026_Defs
import Mathlib

namespace Dangalchev2026

open SimpleGraph in
theorem thm8 (n : ℕ) [NeZero n] (hn : 3 ≤ n) :
    additional (compPrism (star n)) = (((5 * (n : ℚ) ^ 2 - n + 2) / 4 : ℚ) : WithBot ℚ) := by sorry

end Dangalchev2026
