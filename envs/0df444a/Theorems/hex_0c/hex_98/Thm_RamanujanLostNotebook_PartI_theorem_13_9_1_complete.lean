-- Prove2me | Theorems.hex_0c.hex_98.Thm_RamanujanLostNotebook_PartI_theorem_13_9_1_complete
-- name    : RamanujanLostNotebook.PartI.theorem_13_9_1_complete
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-10-11T10:49:01.958566+00:00
-- url     : https://prove2.me/theorems/0c98cc49-928c-4cf1-b41e-78c8ad484a82
-- title:
--   No other polynomial zeros
-- statement:
--   All complex p_n zeros are the n selected real zeros in the displayed parity intervals. Differs from the printed source: we use the polynomial continuation of (13.8.1), cancelling the apparent a-dependent poles as in the proof of Theorem 13.8.2, p.298. This is our explicit representation of the source polynomial, and changes totalized quotient values at its removable singularities; at n=1, q=1/5, a=-5 the normalized polynomial is 1/25 whereas the uncancelled quotient gives zero. Independent pre-compile audit confirmation: regular evaluations of (13.8.1), p.298, agree within 1.61e-86. At n=1,q=.2,a=-5 the full polynomial value, including (q²;q²)_∞, is 0.0383360041025536; its normalized value is 1/25, while the uncancelled totalized quotient gives 0. The polynomial continuation and existing domains are retained.
--
--   **Discrepancy from the printed source.** Differs from the printed source: we use the polynomial continuation of (13.8.1), cancelling the apparent a-dependent poles as in the proof of Theorem 13.8.2, p.298. This is our explicit representation of the source polynomial, and changes totalized quotient values at its removable singularities; at n=1, q=1/5, a=-5 the normalized polynomial is 1/25 whereas the uncancelled quotient gives zero. Independent pre-compile audit confirmation: regular evaluations of (13.8.1), p.298, agree within 1.61e-86. At n=1,q=.2,a=-5 the full polynomial value, including (q²;q²)_∞, is 0.0383360041025536; its normalized value is 1/25, while the uncancelled totalized quotient gives 0. The polynomial continuation and existing domains are retained.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part I, Springer 2005, Chapter 13, Theorem 13.9.1, p. 302.

import Mathlib
import Definitions.hex_88.hex_a9.Def_RamanujanLostNotebook_PartI_ch13_ch13Gaussian
import Definitions.hex_2d.hex_2d.Def_RamanujanLostNotebook_PartI_ch13_ch13P
import Definitions.hex_cf.hex_9d.Def_RamanujanLostNotebook_PartI_ch13_ch13PHi
import Definitions.hex_bb.hex_c9.Def_RamanujanLostNotebook_PartI_ch13_ch13PLo
import Definitions.hex_c7.hex_e7.Def_RamanujanLostNotebook_PartI_ch13_ch13PRoot
import Definitions.hex_b8.hex_db.Def_RamanujanLostNotebook_PartI_ch13_ch13RootIn
import Definitions.hex_c6.hex_5f.Def_RamanujanLostNotebook_PartI_shared_qPochInf

namespace RamanujanLostNotebook.PartI
theorem theorem_13_9_1_complete (q : ℝ) (hq0 : 0 < q) (hq1 : q < 1 / 4) (n : ℕ) (z : ℂ) :
    ch13P (q : ℂ) n z = 0 ↔ ∃ i : ℕ, 0 < i ∧ i ≤ n ∧ z = (ch13PRoot q n i : ℂ) := by sorry
end RamanujanLostNotebook.PartI
