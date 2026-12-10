-- Prove2me | Theorems.hex_46.hex_5b.Thm_Dangalchev2026_s4_values
-- name    : Dangalchev2026.s4_values
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-09T19:40:30.692953+00:00
-- url     : https://prove2.me/theorems/465bb9cd-4701-5ec6-b41f-99adb53d43fa
-- title:
--   $R$ and $A$ of $S_4\bar S_4$
-- statement:
--   $R(S_4\bar S_4)=15$ and $A(S_4\bar S_4)=39/2$.
-- source:
--   C. Dangalchev, Closeness of Complementary Prism Graphs, arXiv:2612.06989v1 (2026), Theorems 7 and 8 at $n=4$

import Definitions.hex_9f.hex_60.Def_Dangalchev2026_Defs
import Mathlib

namespace Dangalchev2026

open SimpleGraph in
theorem s4_values :
    residual (compPrism (star 4)) = ((15 : ℚ) : WithTop ℚ) ∧
    additional (compPrism (star 4)) = ((39 / 2 : ℚ) : WithBot ℚ) := by sorry

end Dangalchev2026
