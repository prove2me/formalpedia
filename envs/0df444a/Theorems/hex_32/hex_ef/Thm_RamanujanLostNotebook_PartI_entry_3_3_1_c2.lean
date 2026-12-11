-- Prove2me | Theorems.hex_32.hex_ef.Thm_RamanujanLostNotebook_PartI_entry_3_3_1_c2
-- name    : RamanujanLostNotebook.PartI.entry_3_3_1_c2
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-10-11T10:19:51.70871+00:00
-- url     : https://prove2.me/theorems/32eff754-7d42-45c1-8a10-b8d85682b939
-- title:
--   Cubic radical identity c2
-- statement:
--   thetaPhi(q)=∑_{j∈ℤ}q^(j²); ch03Cubic(r) is the continued-fraction limit r/(1+(r³+r⁶)/(1+(r⁶+r¹²)/(1+…))); ch03CubicReal(q)=ch03Cubic(signed real cube root of q). For parameters (q : ℝ) (hq : 0 < q) (hq1 : q < 1). Then 2 * ch03CubicReal q = Real.rpow (1 - (thetaPhi (-(q : ℂ))).re ^ 4 / (thetaPhi (-((q : ℂ) ^ 3))).re ^ 4) (1 / 3 : ℝ). The conclusion also asserts all displayed denominator nonvanishing and the required series, products and continued fractions converge. Differs from the printed source: The source leaves the real domain implicit; we state 0 < q < 1 and use positive real radicals. This interpretation follows the positive-variable arguments on pp. 95–97; no complex radical identity is claimed.
--
--   **Discrepancy from the printed source.** Differs from the printed source: The source leaves the real domain implicit; we state 0 < q < 1 and use positive real radicals. This interpretation follows the positive-variable arguments on pp. 95–97; no complex radical identity is claimed.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part I, Springer 2005, Chapter 3, Entry 3.3.1, p. 94.

import Mathlib
import Definitions.hex_17.hex_09.Def_RamanujanLostNotebook_PartI_ch03_ch03Continuants
import Definitions.hex_2c.hex_db.Def_RamanujanLostNotebook_PartI_ch03_ch03Convergent
import Definitions.hex_5f.hex_18.Def_RamanujanLostNotebook_PartI_ch03_ch03Cubic
import Definitions.hex_70.hex_7f.Def_RamanujanLostNotebook_PartI_ch03_ch03CubicConverges
import Definitions.hex_aa.hex_c2.Def_RamanujanLostNotebook_PartI_ch03_ch03CubicReal
import Definitions.hex_14.hex_e4.Def_RamanujanLostNotebook_PartI_ch03_ch03SequenceValue
import Definitions.hex_cd.hex_87.Def_RamanujanLostNotebook_PartI_ch03_ch03SignedRoot
import Definitions.hex_cb.hex_ee.Def_RamanujanLostNotebook_PartI_shared_thetaPhi

namespace RamanujanLostNotebook.PartI
theorem entry_3_3_1_c2 (q : ℝ) (hq : 0 < q) (hq1 : q < 1) :
    (ch03CubicConverges ((ch03SignedRoot q) : ℂ)) ∧
    ((((thetaPhi (-((q : ℂ) ^ 3)))).re ^ 4) ≠ 0) ∧
    (Summable (fun j : ℤ => (-(q : ℂ)) ^ (j.natAbs ^ 2))) ∧
    (Summable (fun j : ℤ => (-((q : ℂ) ^ 3)) ^ (j.natAbs ^ 2))) ∧
    (2 * ch03CubicReal q = Real.rpow (1 - (thetaPhi (-(q : ℂ))).re ^ 4 / (thetaPhi (-((q : ℂ) ^ 3))).re ^ 4) (1 / 3 : ℝ)) := by sorry
end RamanujanLostNotebook.PartI
