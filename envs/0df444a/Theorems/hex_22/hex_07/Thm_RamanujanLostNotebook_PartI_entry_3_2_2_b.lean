-- Prove2me | Theorems.hex_22.hex_07.Thm_RamanujanLostNotebook_PartI_entry_3_2_2_b
-- name    : RamanujanLostNotebook.PartI.entry_3_2_2_b
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-10-11T10:18:52.607675+00:00
-- url     : https://prove2.me/theorems/2207f645-bb32-45c1-bdfe-608a3d0fbdac
-- title:
--   Rogers–Ramanujan product b
-- statement:
--   (a;q)_n=∏_{k=0}^{n-1}(1-a q^k); (a;q)_∞=∏_{k≥0}(1-a q^k); rrH(q)=∑_{j≥0}q^(j²+j)/(q;q)_j. For parameters (q : ℂ) (hq : ‖q‖ < 1). Then rrH q = 1 / (qPochInf (q ^ 2) (q ^ 5) * qPochInf (q ^ 3) (q ^ 5)). The conclusion also asserts all displayed denominator nonvanishing and the required series, products and continued fractions converge.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part I, Springer 2005, Chapter 3, Entry 3.2.2, p. 87.

import Mathlib
import Definitions.hex_07.hex_a4.Def_RamanujanLostNotebook_PartI_shared_qPoch
import Definitions.hex_c6.hex_5f.Def_RamanujanLostNotebook_PartI_shared_qPochInf
import Definitions.hex_3e.hex_0d.Def_RamanujanLostNotebook_PartI_shared_rrH

namespace RamanujanLostNotebook.PartI
theorem entry_3_2_2_b (q : ℂ) (hq : ‖q‖ < 1) :
    (Summable (fun n : ℕ => q ^ (n ^ 2 + n) / qPoch q q n)) ∧
    ((((qPochInf (q ^ 2)) (q ^ 5)) * ((qPochInf (q ^ 3)) (q ^ 5))) ≠ 0) ∧
    (Multipliable (fun k : ℕ => 1 - (q ^ 2) * (q ^ 5) ^ k)) ∧
    (Multipliable (fun k : ℕ => 1 - (q ^ 3) * (q ^ 5) ^ k)) ∧
    (∀ j : ℕ, qPoch q q j ≠ 0) ∧
    (rrH q = 1 / (qPochInf (q ^ 2) (q ^ 5) * qPochInf (q ^ 3) (q ^ 5))) := by sorry
end RamanujanLostNotebook.PartI
