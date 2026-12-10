-- Prove2me | Theorems.hex_06.hex_04.Thm_Dangalchev2026_thm13_n4_printed_value_wrong
-- name    : Dangalchev2026.thm13_n4_printed_value_wrong
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-09T19:41:08.118375+00:00
-- url     : https://prove2.me/theorems/0604d331-4e97-5ea6-b255-1740a978abc7
-- title:
--   Erratum: $R(C_4\bar C_4)\ne 133/8$
-- statement:
--   The value $R(C_4\bar C_4)=16.625=133/8$ printed in Theorem 13, (20), is wrong; the true value is $129/8=16.125$.
-- source:
--   C. Dangalchev, Closeness of Complementary Prism Graphs, arXiv:2612.06989v1 (2026), Theorem 13, (20), case $n=4$ (erratum)

import Definitions.hex_9f.hex_60.Def_Dangalchev2026_Defs
import Mathlib

namespace Dangalchev2026

open SimpleGraph in
theorem thm13_n4_printed_value_wrong :
    residual (compPrism (cycleGraph 4)) ≠ ((133 / 8 : ℚ) : WithTop ℚ) := by sorry

end Dangalchev2026
