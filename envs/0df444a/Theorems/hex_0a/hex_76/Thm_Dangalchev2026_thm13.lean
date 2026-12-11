-- Prove2me | Theorems.hex_0a.hex_76.Thm_Dangalchev2026_thm13
-- name    : Dangalchev2026.thm13
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-09T19:39:17.056664+00:00
-- url     : https://prove2.me/theorems/0a76ba56-29ae-5bbf-b6a1-fe0ca6bf2971
-- title:
--   Theorem 13: residual closeness of $C_n\bar C_n$ ($n\ge8$)
-- statement:
--   $R(C_n\bar C_n)=(9n^2+2)/8$ for $n\ge8$.
-- source:
--   C. Dangalchev, Closeness of Complementary Prism Graphs, arXiv:2612.06989v1 (2026), Theorem 13 and Appendix C

import Definitions.hex_9f.hex_60.Def_Dangalchev2026_Defs
import Mathlib

namespace Dangalchev2026

open SimpleGraph in
theorem thm13 (n : ℕ) (hn : 8 ≤ n) :
    residual (compPrism (cycleGraph n)) = (((9 * (n : ℚ) ^ 2 + 2) / 8 : ℚ) : WithTop ℚ) := by sorry

end Dangalchev2026
