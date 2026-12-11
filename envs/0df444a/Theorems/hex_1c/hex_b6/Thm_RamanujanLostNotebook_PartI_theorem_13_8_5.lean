-- Prove2me | Theorems.hex_1c.hex_b6.Thm_RamanujanLostNotebook_PartI_theorem_13_8_5
-- name    : RamanujanLostNotebook.PartI.theorem_13_8_5
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-10-11T10:48:02.61871+00:00
-- url     : https://prove2.me/theorems/1cb6ac34-4f5b-4afa-a12c-378e5fe2347a
-- title:
--   Positive intervals of the barred family
-- statement:
--   For 0<q<1/4, 2i≤n, and -q^(-4i-1)<a<-q^(1-4i), pbar_n(a)>0, including n=i=0.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part I, Springer 2005, Chapter 13, Theorem 13.8.5, p. 301.

import Mathlib
import Definitions.hex_88.hex_a9.Def_RamanujanLostNotebook_PartI_ch13_ch13Gaussian
import Definitions.hex_22.hex_57.Def_RamanujanLostNotebook_PartI_ch13_ch13PBar
import Definitions.hex_c6.hex_5f.Def_RamanujanLostNotebook_PartI_shared_qPochInf

namespace RamanujanLostNotebook.PartI
theorem theorem_13_8_5 (q : ℝ) (hq0 : 0 < q) (hq1 : q < 1 / 4) (n i : ℕ) (hi : 2 * i ≤ n) (a : ℝ)
    (ha0 : -(q ^ (4 * i + 1))⁻¹ < a)
    (ha1 : a < -(q ^ (1 - 4 * (i : ℤ)))) :
    0 < (ch13PBar (q : ℂ) n (a : ℂ)).re := by sorry
end RamanujanLostNotebook.PartI
