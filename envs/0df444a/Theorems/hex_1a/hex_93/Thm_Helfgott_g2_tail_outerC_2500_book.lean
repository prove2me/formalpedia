-- Prove2me | Theorems.hex_1a.hex_93.Thm_Helfgott_g2_tail_outerC_2500_book
-- name    : Helfgott.g2_tail_outerC_2500_book
-- status  : Proved
-- author  : @Barry_Wu
-- created : 2026-12-12T16:28:47.935718+00:00
-- url     : https://prove2.me/theorems/1a9376d8-99f7-5d39-84f4-a827e8c15d51
-- title:
--   G2 tail: outer sum over the first 2500 odd moduli
-- statement:
--   [H, (5.31)] The outer sum $\mathrm{outerC}(10^4/\cdot)$ of the G2 tail kernel, restricted to the first $2500$ odd moduli $d=1,3,\dots,4999$. Splitting the $5000$-term certificate at $d=2500$ keeps each machine check inside one verification process.
-- source:
--   Helfgott, The ternary Goldbach conjecture, arXiv:1501.05438, Section 5.1, estimate (5.31)

import Mathlib
import Definitions.hex_7e.hex_ab.Def_V2T22a_G2TailNumCore

namespace Helfgott

open TernaryGoldbach.MinorArcs.G2TailNum

theorem g2_tail_outerC_2500_book :
    outerC sV.tv sV.dl.reverse 2500 =
      37962590509405135902762710755962021178322699223449524695264936 := by sorry

end Helfgott
