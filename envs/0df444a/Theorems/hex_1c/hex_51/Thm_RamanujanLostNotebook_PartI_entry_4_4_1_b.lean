-- Prove2me | Theorems.hex_1c.hex_51.Thm_RamanujanLostNotebook_PartI_entry_4_4_1_b
-- name    : RamanujanLostNotebook.PartI.entry_4_4_1_b
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-10-11T12:02:35.769323+00:00
-- url     : https://prove2.me/theorems/1c51376d-d791-41a3-bf19-0df0555e8962
-- title:
--   Cubic reciprocal as a Lambert quotient
-- statement:
--   Define C(q)=∏_{k≥0}(1−q^{5k+2})(1−q^{5k+3})/((1−q^{5k+1})(1−q^{5k+4})); let v_n and u_n be the integer Taylor coefficients of C and 1/C respectively. Write L_{m,i,j}(q)=∑_{n∈ℤ}q^{in}/(1−q^{mn+j}), and K_j(q,n)=q^{5n²+2jn}(1+q^{5n+j})/(1−q^{5n+j}). For complex |q|<1, 1/C(q)³=(∑_{n≥0}K_2(q,n)−q∑_{n≥0}K_3(q,n))/(∑_{n≥0}K_1(q,n)−q³∑_{n≥0}K_4(q,n)). All displayed series converge absolutely, and C(q) and the quotient denominator are nonzero.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part I, Springer 2005, Chapter 4, Entry 4.4.1, p. 117, eq. (4.4.2).

import Mathlib
import Definitions.hex_1a.hex_48.Def_RamanujanLostNotebook_PartI_ch04_ch04C
import Definitions.hex_2c.hex_c9.Def_RamanujanLostNotebook_PartI_ch04_ch04QuadraticLambertTerm
import Definitions.hex_c6.hex_5f.Def_RamanujanLostNotebook_PartI_shared_qPochInf

namespace RamanujanLostNotebook.PartI
theorem entry_4_4_1_b (q : ℂ) (hq : ‖q‖ < 1) :
    ch04C q ≠ 0 ∧ Summable (fun n : ℕ => ch04QuadraticLambertTerm 1 q (n : ℤ)) ∧
    Summable (fun n : ℕ => ch04QuadraticLambertTerm 2 q (n : ℤ)) ∧
    Summable (fun n : ℕ => ch04QuadraticLambertTerm 3 q (n : ℤ)) ∧
    Summable (fun n : ℕ => ch04QuadraticLambertTerm 4 q (n : ℤ)) ∧
    ((∑' n : ℕ, ch04QuadraticLambertTerm 1 q (n : ℤ)) - q ^ 3 * (∑' n : ℕ, ch04QuadraticLambertTerm 4 q (n : ℤ))) ≠ 0 ∧ 1 / ch04C q ^ 3 = ((∑' n : ℕ, ch04QuadraticLambertTerm 2 q (n : ℤ)) - q * (∑' n : ℕ, ch04QuadraticLambertTerm 3 q (n : ℤ))) / ((∑' n : ℕ, ch04QuadraticLambertTerm 1 q (n : ℤ)) - q ^ 3 * (∑' n : ℕ, ch04QuadraticLambertTerm 4 q (n : ℤ))) := by sorry
end RamanujanLostNotebook.PartI
