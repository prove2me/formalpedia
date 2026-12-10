-- Prove2me | Theorems.hex_2e.hex_be.Thm_RamanujanLostNotebook_PartI_equation_10_1_2
-- name    : RamanujanLostNotebook.PartI.equation_10_1_2
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-10-11T02:38:57.635295+00:00
-- url     : https://prove2.me/theorems/2ebe6eed-cbf6-47f2-9ebb-85ed8fb39c0a
-- title:
--   Rogers–Ramanujan product identity 2
-- statement:
--   For every complex q with |q|<1, the series sum_(n≥0) q^(n²+n)/(q;q)_n has sum 1/((q^2;q^5)_infinity (q^3;q^5)_infinity); all finite denominators and both infinite denominator products are nonzero.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part I, Springer 2005, Chapter 10, Section 10.1, p. 241, eq. (10.1.2).

import Mathlib
import Definitions.hex_07.hex_a4.Def_RamanujanLostNotebook_PartI_shared_qPoch
import Definitions.hex_c6.hex_5f.Def_RamanujanLostNotebook_PartI_shared_qPochInf
open scoped BigOperators

namespace RamanujanLostNotebook.PartI
theorem equation_10_1_2 (q : ℂ) (hq : ‖q‖ < 1) :
    (∀ n : ℕ, qPoch q q n ≠ 0) ∧
    qPochInf (q ^ 2) (q ^ 5) ≠ 0 ∧
    qPochInf (q ^ 3) (q ^ 5) ≠ 0 ∧
    HasSum (fun n : ℕ => q ^ (n ^ 2 + n) / qPoch q q n)
      (1 / (qPochInf (q ^ 2) (q ^ 5) *
        qPochInf (q ^ 3) (q ^ 5))) := by sorry
end RamanujanLostNotebook.PartI
