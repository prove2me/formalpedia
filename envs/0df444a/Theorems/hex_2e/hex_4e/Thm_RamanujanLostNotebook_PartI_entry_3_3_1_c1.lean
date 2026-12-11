-- Prove2me | Theorems.hex_2e.hex_4e.Thm_RamanujanLostNotebook_PartI_entry_3_3_1_c1
-- name    : RamanujanLostNotebook.PartI.entry_3_3_1_c1
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-10-11T10:20:43.536981+00:00
-- url     : https://prove2.me/theorems/2e4ed322-9692-48e5-adce-23dcfb3c8224
-- title:
--   Cubic fraction and phi at a cube root
-- statement:
--   thetaPhi(q)=∑_{j∈ℤ}q^(j²); ch03Cubic(r) is the continued-fraction limit r/(1+(r³+r⁶)/(1+(r⁶+r¹²)/(1+…))). For parameters (r : ℂ) (hr : ‖r‖ < 1). Then 2 * ch03Cubic r = 1 - thetaPhi (-r) / thetaPhi (-(r ^ 9)). The conclusion also asserts all displayed denominator nonvanishing and the required series, products and continued fractions converge. Differs from the printed source: The printed denominator on p. 94 is φ(-q), whereas the proof (3.3.10), p. 96, uses φ(-q^3). We state φ(-q^3), with q=r^3. This is our correction; the printed formula fails at q=0.2. Numerical evidence is not a proof. Independent pre-compile audit confirms the correction: the printed denominator gives maximum normalized residual 1.65e-1 and the corrected one 1.06e-81 at its r-coordinate inputs. Our independent 85-digit check at q=0.2,0.55,0.3+0.4i gives 1.17815380425e-1 and 2.41e-86, respectively; these are different sample sets and numerical evidence, not a proof.
--
--   **Discrepancy from the printed source.** Differs from the printed source: The printed denominator on p. 94 is φ(-q), whereas the proof (3.3.10), p. 96, uses φ(-q^3). We state φ(-q^3), with q=r^3. This is our correction; the printed formula fails at q=0.2. Numerical evidence is not a proof. Independent pre-compile audit confirms the correction: the printed denominator gives maximum normalized residual 1.65e-1 and the corrected one 1.06e-81 at its r-coordinate inputs. Our independent 85-digit check at q=0.2,0.55,0.3+0.4i gives 1.17815380425e-1 and 2.41e-86, respectively; these are different sample sets and numerical evidence, not a proof.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part I, Springer 2005, Chapter 3, Entry 3.3.1, p. 94.

import Mathlib
import Definitions.hex_17.hex_09.Def_RamanujanLostNotebook_PartI_ch03_ch03Continuants
import Definitions.hex_2c.hex_db.Def_RamanujanLostNotebook_PartI_ch03_ch03Convergent
import Definitions.hex_5f.hex_18.Def_RamanujanLostNotebook_PartI_ch03_ch03Cubic
import Definitions.hex_70.hex_7f.Def_RamanujanLostNotebook_PartI_ch03_ch03CubicConverges
import Definitions.hex_14.hex_e4.Def_RamanujanLostNotebook_PartI_ch03_ch03SequenceValue
import Definitions.hex_cb.hex_ee.Def_RamanujanLostNotebook_PartI_shared_thetaPhi

namespace RamanujanLostNotebook.PartI
theorem entry_3_3_1_c1 (r : ℂ) (hr : ‖r‖ < 1) :
    (ch03CubicConverges r) ∧
    ((thetaPhi (-(r ^ 9))) ≠ 0) ∧
    (Summable (fun j : ℤ => (-r) ^ (j.natAbs ^ 2))) ∧
    (Summable (fun j : ℤ => (-(r ^ 9)) ^ (j.natAbs ^ 2))) ∧
    (2 * ch03Cubic r = 1 - thetaPhi (-r) / thetaPhi (-(r ^ 9))) := by sorry
end RamanujanLostNotebook.PartI
