-- Prove2me | Theorems.hex_00.hex_a4.Thm_RamanujanLostNotebook_PartI_entry_3_2_5
-- name    : RamanujanLostNotebook.PartI.entry_3_2_5
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-10-11T10:21:11.43408+00:00
-- url     : https://prove2.me/theorems/00a42113-ade9-4490-81d8-d0b260e96047
-- title:
--   Lambert series and the Rogers fraction
-- statement:
--   (a;q)_∞=∏_{k≥0}(1-a q^k); eulerF(q)=(q;q)_∞, the book’s f(-q); ch03RRF(q) is the limit of the finite convergents of 1/(1+q/(1+q²/(1+…))); ch03LambertTerm(q,k,j)=(j+1)q^(j+1)/(1-q^(j+1))-k(j+1)q^(k(j+1))/(1-q^(k(j+1))). For parameters (q : ℂ) (hq : ‖q‖ < 1) (hq0 : q ≠ 0). Let v=q * ch03RRF (q ^ 5). Then q * (v + 1 / v) * (eulerF (q ^ 5) ^ 5 / eulerF q) = 1 + 1 * ∑' n : ℕ, ch03LambertTerm q 25 n. The conclusion also asserts all displayed denominator nonvanishing and the required series, products and continued fractions converge. Differs from the printed source: The printed open unit disc includes q=0, where the displayed reciprocal of v or v^5 is undefined. We state 0<|q|<1 (q≠0) without filling in a removable value. Denominator nonvanishing and continued-fraction convergence are conclusions.
--
--   **Discrepancy from the printed source.** Differs from the printed source: The printed open unit disc includes q=0, where the displayed reciprocal of v or v^5 is undefined. We state 0<|q|<1 (q≠0) without filling in a removable value. Denominator nonvanishing and continued-fraction convergence are conclusions.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part I, Springer 2005, Chapter 3, Entry 3.2.5, p. 87.

import Mathlib
import Definitions.hex_17.hex_09.Def_RamanujanLostNotebook_PartI_ch03_ch03Continuants
import Definitions.hex_2c.hex_db.Def_RamanujanLostNotebook_PartI_ch03_ch03Convergent
import Definitions.hex_db.hex_d5.Def_RamanujanLostNotebook_PartI_ch03_ch03LambertTerm
import Definitions.hex_9c.hex_bb.Def_RamanujanLostNotebook_PartI_ch03_ch03RRConverges
import Definitions.hex_c9.hex_70.Def_RamanujanLostNotebook_PartI_ch03_ch03RRF
import Definitions.hex_14.hex_e4.Def_RamanujanLostNotebook_PartI_ch03_ch03SequenceValue
import Definitions.hex_84.hex_1c.Def_RamanujanLostNotebook_PartI_shared_eulerF
import Definitions.hex_c6.hex_5f.Def_RamanujanLostNotebook_PartI_shared_qPochInf

namespace RamanujanLostNotebook.PartI
theorem entry_3_2_5 (q : ℂ) (hq : ‖q‖ < 1) (hq0 : q ≠ 0) :
  let v : ℂ := q * ch03RRF (q ^ 5)
  (Summable (ch03LambertTerm q 25)) ∧
  (ch03RRConverges (q ^ 5)) ∧
  (v ≠ 0) ∧
  ((eulerF q) ≠ 0) ∧
  (Multipliable (fun k : ℕ => 1 - (q ^ 5) * (q ^ 5) ^ k)) ∧
  (Multipliable (fun k : ℕ => 1 - q * q ^ k)) ∧
  ((q * (v + 1 / v) * (eulerF (q ^ 5) ^ 5 / eulerF q)) = (1 + 1 * ∑' n : ℕ, ch03LambertTerm q 25 n)) := by sorry
end RamanujanLostNotebook.PartI
