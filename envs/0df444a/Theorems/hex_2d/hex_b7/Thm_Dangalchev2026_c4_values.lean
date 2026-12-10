-- Prove2me | Theorems.hex_2d.hex_b7.Thm_Dangalchev2026_c4_values
-- name    : Dangalchev2026.c4_values
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-09T19:40:43.210605+00:00
-- url     : https://prove2.me/theorems/2db74669-2dcc-51d5-b912-7f70ac9bfcc4
-- title:
--   $C$, $R$ and $A$ of $C_4\bar C_4$ (corrected $R$)
-- statement:
--   $C(C_4\bar C_4)=18$, $R(C_4\bar C_4)=129/8$ and $A(C_4\bar C_4)=77/4$.
-- source:
--   C. Dangalchev, Closeness of Complementary Prism Graphs, arXiv:2612.06989v1 (2026), Theorems 12 to 14 at $n=4$ and Appendix C

import Definitions.hex_9f.hex_60.Def_Dangalchev2026_Defs
import Mathlib

namespace Dangalchev2026

open SimpleGraph in
theorem c4_values :
    closeness (compPrism (cycleGraph 4)) = 18 ∧
    residual (compPrism (cycleGraph 4)) = ((129 / 8 : ℚ) : WithTop ℚ) ∧
    additional (compPrism (cycleGraph 4)) = ((77 / 4 : ℚ) : WithBot ℚ) := by sorry

end Dangalchev2026
