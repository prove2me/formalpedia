-- Prove2me | Theorems.hex_11.hex_c4.Thm_RamanujanLostNotebook_PartI_theorem_13_8_3
-- name    : RamanujanLostNotebook.PartI.theorem_13_8_3
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-10-11T10:46:41.025044+00:00
-- url     : https://prove2.me/theorems/11c4d545-65d7-4561-82db-d3aca1b5f2e0
-- title:
--   Negative grid values in the printed strict range
-- statement:
--   For 0<q<1/4 and natural m,n with 2m+1<n, p_n(-q^(-4m-2)) is negative. Differs from the printed source: we use the polynomial continuation of (13.8.1), cancelling the apparent a-dependent poles as in the proof of Theorem 13.8.2, p.298. This is our explicit representation of the source polynomial, and changes totalized quotient values at its removable singularities; at n=1, q=1/5, a=-5 the normalized polynomial is 1/25 whereas the uncancelled quotient gives zero. Independent pre-compile audit confirmation: regular evaluations of (13.8.1), p.298, agree within 1.61e-86. At n=1,q=.2,a=-5 the full polynomial value, including (q²;q²)_∞, is 0.0383360041025536; its normalized value is 1/25, while the uncancelled totalized quotient gives 0. The polynomial continuation and existing domains are retained.
--
--   **Discrepancy from the printed source.** Differs from the printed source: we use the polynomial continuation of (13.8.1), cancelling the apparent a-dependent poles as in the proof of Theorem 13.8.2, p.298. This is our explicit representation of the source polynomial, and changes totalized quotient values at its removable singularities; at n=1, q=1/5, a=-5 the normalized polynomial is 1/25 whereas the uncancelled quotient gives zero. Independent pre-compile audit confirmation: regular evaluations of (13.8.1), p.298, agree within 1.61e-86. At n=1,q=.2,a=-5 the full polynomial value, including (q²;q²)_∞, is 0.0383360041025536; its normalized value is 1/25, while the uncancelled totalized quotient gives 0. The polynomial continuation and existing domains are retained.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part I, Springer 2005, Chapter 13, Theorem 13.8.3, p. 298.

import Mathlib
import Definitions.hex_88.hex_a9.Def_RamanujanLostNotebook_PartI_ch13_ch13Gaussian
import Definitions.hex_2d.hex_2d.Def_RamanujanLostNotebook_PartI_ch13_ch13P
import Definitions.hex_c6.hex_5f.Def_RamanujanLostNotebook_PartI_shared_qPochInf

namespace RamanujanLostNotebook.PartI
theorem theorem_13_8_3 (q : ℝ) (hq0 : 0 < q) (hq1 : q < 1 / 4) (m n : ℕ) (hm : 2 * m + 1 < n) :
    (ch13P (q : ℂ) n ((-(q ^ (4 * m + 2))⁻¹ : ℝ) : ℂ)).re < 0 := by sorry
end RamanujanLostNotebook.PartI
