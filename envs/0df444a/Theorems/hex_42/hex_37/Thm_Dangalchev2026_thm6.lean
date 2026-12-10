-- Prove2me | Theorems.hex_42.hex_37.Thm_Dangalchev2026_thm6
-- name    : Dangalchev2026.thm6
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-09T19:35:51.610898+00:00
-- url     : https://prove2.me/theorems/42375c81-4313-5897-8f7a-bdefdc926054
-- title:
--   Theorem 6: closeness of $S_n\bar S_n$
-- statement:
--   $C(S_n\bar S_n)=(5n^2-2n+1)/4$ for every $n\ge1$ (the paper states $n\ge3$).
-- source:
--   C. Dangalchev, Closeness of Complementary Prism Graphs, arXiv:2612.06989v1 (2026), Theorem 6

import Definitions.hex_9f.hex_60.Def_Dangalchev2026_Defs
import Mathlib

namespace Dangalchev2026

open SimpleGraph in
theorem thm6 (n : ℕ) [NeZero n] :
    closeness (compPrism (star n)) = (5 * (n : ℚ) ^ 2 - 2 * n + 1) / 4 := by sorry

end Dangalchev2026
