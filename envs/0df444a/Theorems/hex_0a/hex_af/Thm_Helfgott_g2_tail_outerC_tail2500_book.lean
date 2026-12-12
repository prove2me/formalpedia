-- Prove2me | Theorems.hex_0a.hex_af.Thm_Helfgott_g2_tail_outerC_tail2500_book
-- name    : Helfgott.g2_tail_outerC_tail2500_book
-- status  : Proved
-- author  : @Barry_Wu
-- created : 2026-12-12T16:29:00.439298+00:00
-- url     : https://prove2.me/theorems/0aaf8e2c-77f8-54a8-a1a0-48e478a1752b
-- title:
--   G2 tail: the second block of odd moduli
-- statement:
--   [H, (5.31)] The remaining block $d=5001,5003,\dots,9999$ of the G2 tail outer sum, stated as a sum over the index shift $k=d\mapsto 2(2500+k)+1$ so that it composes with `Helfgott.g2_tail_outerC_2500_book` through $\sum_{i<5000}=\sum_{i<2500}+\sum_{2500\le i<5000}$.
-- source:
--   Helfgott, The ternary Goldbach conjecture, arXiv:1501.05438, Section 5.1, estimate (5.31)

import Mathlib
import Definitions.hex_7e.hex_ab.Def_V2T22a_G2TailNumCore

namespace Helfgott

open TernaryGoldbach.MinorArcs.G2TailNum

theorem g2_tail_outerC_tail2500_book :
    (Finset.range 2500).sum (fun k => termC sV.tv sV.dl.reverse (2 * (2500 + k) + 1)) =
      2012127206316125214966091937521708336479998416249328313895635 := by sorry

end Helfgott
