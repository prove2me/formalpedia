-- Prove2me | Theorems.hex_0a.hex_7b.Thm_RamanujanLostNotebook_PartI_entry_13_6_1_y3
-- name    : RamanujanLostNotebook.PartI.entry_13_6_1_y3
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-10-11T10:47:42.740475+00:00
-- url     : https://prove2.me/theorems/0a7b0e8a-927a-4ec1-86f2-e7d48f582387
-- title:
--   Explicit recursive coefficient y3
-- statement:
--   For real 0<q<1/4, let y_i be the uniquely determined family solving (13.5.1), explicitly encoded by the partition recursion in this file, and ψ(q)=∑_(n≥0)q^(n(n+1)/2). Then y_3=(q+q³)/((1-q)(1-q²)(1-q³)ψ(q)²) - [∑_(n≥0)(2n+1)q^(2n+1)/(1-q^(2n+1))]/((1-q)³ψ(q)^6).
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part I, Springer 2005, Chapter 13, Entry 13.6.1, p. 285, eq. (13.1.4).

import Mathlib
import Definitions.hex_cb.hex_38.Def_RamanujanLostNotebook_PartI_ch13_ch13Falling
import Definitions.hex_9f.hex_ac.Def_RamanujanLostNotebook_PartI_ch13_ch13OddLambert
import Definitions.hex_26.hex_77.Def_RamanujanLostNotebook_PartI_ch13_ch13Partitions
import Definitions.hex_1d.hex_04.Def_RamanujanLostNotebook_PartI_ch13_ch13Rec
import Definitions.hex_e7.hex_65.Def_RamanujanLostNotebook_PartI_ch13_ch13ThetaScaled
import Definitions.hex_b1.hex_7e.Def_RamanujanLostNotebook_PartI_ch13_ch13Y
import Definitions.hex_bb.hex_c3.Def_RamanujanLostNotebook_PartI_ch13_ch13YVec
import Definitions.hex_07.hex_a4.Def_RamanujanLostNotebook_PartI_shared_qPoch
import Definitions.hex_24.hex_2d.Def_RamanujanLostNotebook_PartI_shared_thetaPsi

namespace RamanujanLostNotebook.PartI
theorem entry_13_6_1_y3 (q : ℝ) (hq0 : 0 < q) (hq1 : q < 1 / 4) :
    thetaPsi (q : ℂ) ≠ 0 ∧
    ch13Y (q : ℂ) 3 = ((q : ℂ) + (q : ℂ) ^ 3) / ((1 - (q : ℂ)) * (1 - (q : ℂ) ^ 2) * (1 - (q : ℂ) ^ 3) * thetaPsi (q : ℂ) ^ 2) -
      ch13OddLambert (q : ℂ) / ((1 - (q : ℂ)) ^ 3 * thetaPsi (q : ℂ) ^ 6) := by sorry
end RamanujanLostNotebook.PartI
