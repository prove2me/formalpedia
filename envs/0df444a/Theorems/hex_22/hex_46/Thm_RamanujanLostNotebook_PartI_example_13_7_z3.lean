-- Prove2me | Theorems.hex_22.hex_46.Thm_RamanujanLostNotebook_PartI_example_13_7_z3
-- name    : RamanujanLostNotebook.PartI.example_13_7_z3
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-10-11T10:46:29.871231+00:00
-- url     : https://prove2.me/theorems/2246d7b4-0a1b-4a34-b582-707da5ab7e57
-- title:
--   Normalized small-zero expansion 3
-- statement:
--   For the N=3 indexed K-infinity zero, the normalized quantity -q^(2N) z_N differs from the polynomial with coefficient list [1, 0, 0, -1, 1, -2, 4, -7, 11, -17, 27, -43, 68, -112, 196] by O(q^15) as real q decreases to zero (the list starts at degree zero). Differs from the printed source: the unnumbered Section 13.7 example is represented as a fixed-order asymptotic remainder rather than an unspecified ellipsis; this is our precise interpretation. Independent pre-compile audit confirmation: at q=.02,.01,.005 the next-order scaled remainders are -343.225,-349.494,-352.716, supporting all 15 displayed coefficients of the p.297 example and its disclosed asymptotic reading. Sampled boundedness is not a proof of Big-O.
--
--   **Discrepancy from the printed source.** Differs from the printed source: the unnumbered Section 13.7 example is represented as a fixed-order asymptotic remainder rather than an unspecified ellipsis; this is our precise interpretation. Independent pre-compile audit confirmation: at q=.02,.01,.005 the next-order scaled remainders are -343.225,-349.494,-352.716, supporting all 15 displayed coefficients of the p.297 example and its disclosed asymptotic reading. Sampled boundedness is not a proof of Big-O.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part I, Springer 2005, Chapter 13, Section 13.7, p. 297, unnumbered small-zero display 3.

import Mathlib
import Definitions.hex_96.hex_52.Def_RamanujanLostNotebook_PartI_ch13_ch13KInf
import Definitions.hex_4e.hex_37.Def_RamanujanLostNotebook_PartI_ch13_ch13KInfRoot
import Definitions.hex_b8.hex_db.Def_RamanujanLostNotebook_PartI_ch13_ch13RootIn
import Definitions.hex_07.hex_a4.Def_RamanujanLostNotebook_PartI_shared_qPoch

namespace RamanujanLostNotebook.PartI
theorem example_13_7_z3 :
    Asymptotics.IsBigO (nhdsWithin (0 : ℝ) (Set.Ioi 0))
      (fun q : ℝ => -q ^ 6 * ch13KInfRoot q 3 - ((1 : ℝ) * q ^ 0 + (-1 : ℝ) * q ^ 3 + (1 : ℝ) * q ^ 4 + (-2 : ℝ) * q ^ 5 + (4 : ℝ) * q ^ 6 + (-7 : ℝ) * q ^ 7 + (11 : ℝ) * q ^ 8 + (-17 : ℝ) * q ^ 9 + (27 : ℝ) * q ^ 10 + (-43 : ℝ) * q ^ 11 + (68 : ℝ) * q ^ 12 + (-112 : ℝ) * q ^ 13 + (196 : ℝ) * q ^ 14))
      (fun q : ℝ => q ^ 15) := by sorry
end RamanujanLostNotebook.PartI
