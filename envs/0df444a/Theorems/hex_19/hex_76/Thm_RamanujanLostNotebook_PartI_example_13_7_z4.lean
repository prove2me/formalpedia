-- Prove2me | Theorems.hex_19.hex_76.Thm_RamanujanLostNotebook_PartI_example_13_7_z4
-- name    : RamanujanLostNotebook.PartI.example_13_7_z4
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-10-11T10:46:52.313859+00:00
-- url     : https://prove2.me/theorems/19769d1b-7d62-477e-bd5d-287b7732d2b3
-- title:
--   Normalized small-zero expansion 4
-- statement:
--   For the N=4 indexed K-infinity zero, the normalized quantity -q^(2N) z_N differs from the polynomial with coefficient list [1, 0, 0, 0, -1, 1, -2, 4, -7, 11, -17, 27, -42, 62, -91, 138, -213, 334, -549, 957] by O(q^20) as real q decreases to zero (the list starts at degree zero). Differs from the printed source: the unnumbered Section 13.7 example is represented as a fixed-order asymptotic remainder rather than an unspecified ellipsis; this is our precise interpretation. Independent pre-compile audit confirmation: at q=.02,.01,.005 the next-order scaled remainders are -1679.96,-1710.89,-1726.79, supporting all 20 displayed coefficients of the p.297 example and its disclosed asymptotic reading. Sampled boundedness is not a proof of Big-O.
--
--   **Discrepancy from the printed source.** Differs from the printed source: the unnumbered Section 13.7 example is represented as a fixed-order asymptotic remainder rather than an unspecified ellipsis; this is our precise interpretation. Independent pre-compile audit confirmation: at q=.02,.01,.005 the next-order scaled remainders are -1679.96,-1710.89,-1726.79, supporting all 20 displayed coefficients of the p.297 example and its disclosed asymptotic reading. Sampled boundedness is not a proof of Big-O.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part I, Springer 2005, Chapter 13, Section 13.7, p. 297, unnumbered small-zero display 4.

import Mathlib
import Definitions.hex_96.hex_52.Def_RamanujanLostNotebook_PartI_ch13_ch13KInf
import Definitions.hex_4e.hex_37.Def_RamanujanLostNotebook_PartI_ch13_ch13KInfRoot
import Definitions.hex_b8.hex_db.Def_RamanujanLostNotebook_PartI_ch13_ch13RootIn
import Definitions.hex_07.hex_a4.Def_RamanujanLostNotebook_PartI_shared_qPoch

namespace RamanujanLostNotebook.PartI
theorem example_13_7_z4 :
    Asymptotics.IsBigO (nhdsWithin (0 : ℝ) (Set.Ioi 0))
      (fun q : ℝ => -q ^ 8 * ch13KInfRoot q 4 - ((1 : ℝ) * q ^ 0 + (-1 : ℝ) * q ^ 4 + (1 : ℝ) * q ^ 5 + (-2 : ℝ) * q ^ 6 + (4 : ℝ) * q ^ 7 + (-7 : ℝ) * q ^ 8 + (11 : ℝ) * q ^ 9 + (-17 : ℝ) * q ^ 10 + (27 : ℝ) * q ^ 11 + (-42 : ℝ) * q ^ 12 + (62 : ℝ) * q ^ 13 + (-91 : ℝ) * q ^ 14 + (138 : ℝ) * q ^ 15 + (-213 : ℝ) * q ^ 16 + (334 : ℝ) * q ^ 17 + (-549 : ℝ) * q ^ 18 + (957 : ℝ) * q ^ 19))
      (fun q : ℝ => q ^ 20) := by sorry
end RamanujanLostNotebook.PartI
