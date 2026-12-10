-- Prove2me | Theorems.hex_1a.hex_7c.Thm_Dangalchev2026_c5_values
-- name    : Dangalchev2026.c5_values
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-09T19:40:55.629154+00:00
-- url     : https://prove2.me/theorems/1a7ca191-0bf5-551f-a4f5-1b58510ad9f8
-- title:
--   $C$, $R$ and $A$ of $C_5\bar C_5$
-- statement:
--   $C(C_5\bar C_5)=30$, $R(C_5\bar C_5)=225/8$ and $A(C_5\bar C_5)=61/2$.
-- source:
--   C. Dangalchev, Closeness of Complementary Prism Graphs, arXiv:2612.06989v1 (2026), Theorems 12 to 14 at $n=5$

import Definitions.hex_9f.hex_60.Def_Dangalchev2026_Defs
import Mathlib

namespace Dangalchev2026

open SimpleGraph in
theorem c5_values :
    closeness (compPrism (cycleGraph 5)) = 30 ∧
    residual (compPrism (cycleGraph 5)) = ((225 / 8 : ℚ) : WithTop ℚ) ∧
    additional (compPrism (cycleGraph 5)) = ((61 / 2 : ℚ) : WithBot ℚ) := by sorry

end Dangalchev2026
