-- Prove2me | Theorems.hex_44.hex_fe.Thm_RamanujanLostNotebook_PartI_entry_3_2_3_a
-- name    : RamanujanLostNotebook.PartI.entry_3_2_3_a
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-10-11T10:20:01.880907+00:00
-- url     : https://prove2.me/theorems/44feda61-bf03-49a8-bfe5-7138bb5e78a4
-- title:
--   Alternate Rogers series product a
-- statement:
--   (a;q)_n=∏_{k=0}^{n-1}(1-a q^k); (a;q)_∞=∏_{k≥0}(1-a q^k); ch03G1(q)=∑_{j≥0}q^(j²)/(q⁴;q⁴)_j. For parameters (q : ℂ) (hq : ‖q‖ < 1). Then ch03G1 q = qPochInf (q ^ 2) (q ^ 4) / (qPochInf (q ^ 1) (q ^ 5) * qPochInf (q ^ 4) (q ^ 5)). The conclusion also asserts all displayed denominator nonvanishing and the required series, products and continued fractions converge.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part I, Springer 2005, Chapter 3, Entry 3.2.3, p. 87.

import Mathlib
import Definitions.hex_b0.hex_26.Def_RamanujanLostNotebook_PartI_ch03_ch03G1
import Definitions.hex_07.hex_a4.Def_RamanujanLostNotebook_PartI_shared_qPoch
import Definitions.hex_c6.hex_5f.Def_RamanujanLostNotebook_PartI_shared_qPochInf

namespace RamanujanLostNotebook.PartI
theorem entry_3_2_3_a (q : ℂ) (hq : ‖q‖ < 1) :
    (Summable (fun n : ℕ => q ^ (n ^ 2) / qPoch (q ^ 4) (q ^ 4) n)) ∧
    ((((qPochInf (q ^ 1)) (q ^ 5)) * ((qPochInf (q ^ 4)) (q ^ 5))) ≠ 0) ∧
    (Multipliable (fun k : ℕ => 1 - (q ^ 2) * (q ^ 4) ^ k)) ∧
    (Multipliable (fun k : ℕ => 1 - (q ^ 1) * (q ^ 5) ^ k)) ∧
    (Multipliable (fun k : ℕ => 1 - (q ^ 4) * (q ^ 5) ^ k)) ∧
    (∀ j : ℕ, qPoch (q ^ 4) (q ^ 4) j ≠ 0) ∧
    (ch03G1 q = qPochInf (q ^ 2) (q ^ 4) / (qPochInf (q ^ 1) (q ^ 5) * qPochInf (q ^ 4) (q ^ 5))) := by sorry
end RamanujanLostNotebook.PartI
