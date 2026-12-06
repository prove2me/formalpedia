-- Prove2me | Theorems.hex_09.hex_6a.Thm_RamanujanLostNotebook_PartI_entry_3_2_2_a
-- name    : RamanujanLostNotebook.PartI.entry_3_2_2_a
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-10-11T10:18:37.736363+00:00
-- url     : https://prove2.me/theorems/096a19f0-04d4-4a27-877c-144f2fe6182e
-- title:
--   Rogers–Ramanujan product a
-- statement:
--   (a;q)_n=∏_{k=0}^{n-1}(1-a q^k); (a;q)_∞=∏_{k≥0}(1-a q^k); rrG(q)=∑_{j≥0}q^(j²)/(q;q)_j. For parameters (q : ℂ) (hq : ‖q‖ < 1). Then rrG q = 1 / (qPochInf (q ^ 1) (q ^ 5) * qPochInf (q ^ 4) (q ^ 5)). The conclusion also asserts all displayed denominator nonvanishing and the required series, products and continued fractions converge.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part I, Springer 2005, Chapter 3, Entry 3.2.2, p. 87.

import Mathlib
import Definitions.hex_07.hex_a4.Def_RamanujanLostNotebook_PartI_shared_qPoch
import Definitions.hex_c6.hex_5f.Def_RamanujanLostNotebook_PartI_shared_qPochInf
import Definitions.hex_4d.hex_d2.Def_RamanujanLostNotebook_PartI_shared_rrG

namespace RamanujanLostNotebook.PartI
theorem entry_3_2_2_a (q : ℂ) (hq : ‖q‖ < 1) :
    (Summable (fun n : ℕ => q ^ (n ^ 2) / qPoch q q n)) ∧
    ((((qPochInf (q ^ 1)) (q ^ 5)) * ((qPochInf (q ^ 4)) (q ^ 5))) ≠ 0) ∧
    (Multipliable (fun k : ℕ => 1 - (q ^ 1) * (q ^ 5) ^ k)) ∧
    (Multipliable (fun k : ℕ => 1 - (q ^ 4) * (q ^ 5) ^ k)) ∧
    (∀ j : ℕ, qPoch q q j ≠ 0) ∧
    (rrG q = 1 / (qPochInf (q ^ 1) (q ^ 5) * qPochInf (q ^ 4) (q ^ 5))) := by sorry
end RamanujanLostNotebook.PartI
