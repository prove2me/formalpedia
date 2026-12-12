-- Prove2me | Theorems.hex_41.hex_27.Thm_Helfgott_T2_le_small_book
-- name    : Helfgott.T2_le_small_book
-- status  : Proved
-- author  : @Barry_Wu
-- created : 2026-12-12T05:43:54.950287+00:00
-- url     : https://prove2.me/theorems/4127754e-c4a3-5594-a516-87dd12ddf8ec
-- title:
--   Helfgott.T2_le_small_book
-- statement:
--   For $16\le S<10^4$, $T_2(S)\le0.37273$ ([H, (5.31)], finite range). The proof is a kernel-checked walk over the values of $g_2(n)$, $n\le10^4$: for $S<700$ one has exactly $T_2=\alpha_n+\beta_n/S$, and above that the inequality $T_2(S)\le\tfrac14\int_1^S g_2/y+S^{-1}\int_1^S|g_2|$ together with the tabulated per-step values.

import Mathlib
import Definitions.hex_5c.hex_21.Def_V2T9_T2Defs
import Definitions.hex_ba.hex_c5.Def_V2T42_T2Num

open Real Finset MeasureTheory

namespace Helfgott

open TernaryGoldbach.MinorArcs

theorem T2_le_small_book {S : ℝ} (h1 : 16 ≤ S) (h2 : S < 10000) : T2 S ≤ 0.37273 := by sorry
end Helfgott
