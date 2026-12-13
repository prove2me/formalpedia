-- Prove2me | Theorems.hex_33.hex_75.Thm_Helfgott_tail_integral_le_book
-- name    : Helfgott.tail_integral_le_book
-- status  : Proved
-- author  : @Barry_Wu
-- created : 2026-12-12T05:45:06.625068+00:00
-- url     : https://prove2.me/theorems/3375edec-4119-5502-a10f-2dc29d2f482d
-- title:
--   Helfgott.tail_integral_le_book
-- statement:
--   For $S\ge10^4$, $\int_{10^4}^S|g_2(y)|\,dy/y\le0.0045$. This is the tail estimate of [H, Lemma 5.1.2]: on $(j,j+1]$ the integrand is $|g_2(j)|/y$ and $\sum_{j\ge10^4}|g_2(j)|/j$ is controlled by the explicit bound $g_2(j)\le \mathrm{fodd}$-type majorant, the numerical content being the already verified table `g2_tail_ok_book`.

import Mathlib
import Definitions.hex_5c.hex_21.Def_V2T9_T2Defs
import Definitions.hex_ba.hex_c5.Def_V2T42_T2Num

open Real Finset MeasureTheory

namespace Helfgott

open TernaryGoldbach.MinorArcs

theorem tail_integral_le_book {S : ℝ} (hS : 10000 ≤ S) :
    ∫ y in (10000 : ℝ)..S, |g2 y| / y ≤ 0.0045 := by sorry
end Helfgott
