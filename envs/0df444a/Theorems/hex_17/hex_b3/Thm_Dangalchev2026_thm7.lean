-- Prove2me | Theorems.hex_17.hex_b3.Thm_Dangalchev2026_thm7
-- name    : Dangalchev2026.thm7
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-09T19:36:50.0601+00:00
-- url     : https://prove2.me/theorems/17b38361-d832-5c8f-a1c3-b0178222f00f
-- title:
--   Theorem 7: residual closeness of $S_n\bar S_n$
-- statement:
--   $R(S_n\bar S_n)=(5n^2-5n)/4$ for $n\ge3$.
-- source:
--   C. Dangalchev, Closeness of Complementary Prism Graphs, arXiv:2612.06989v1 (2026), Theorem 7

import Definitions.hex_9f.hex_60.Def_Dangalchev2026_Defs
import Mathlib

namespace Dangalchev2026

open SimpleGraph in
theorem thm7 (n : ℕ) [NeZero n] (hn : 3 ≤ n) :
    residual (compPrism (star n)) = (((5 * (n : ℚ) ^ 2 - 5 * n) / 4 : ℚ) : WithTop ℚ) := by sorry

end Dangalchev2026
