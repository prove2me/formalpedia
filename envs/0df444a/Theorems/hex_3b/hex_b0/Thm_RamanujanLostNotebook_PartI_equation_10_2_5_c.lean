-- Prove2me | Theorems.hex_3b.hex_b0.Thm_RamanujanLostNotebook_PartI_equation_10_2_5_c
-- name    : RamanujanLostNotebook.PartI.equation_10_2_5_c
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-10-11T02:40:34.08122+00:00
-- url     : https://prove2.me/theorems/3bb0e1a2-ae71-4d35-8ffb-2e6f1294f537
-- title:
--   Theta product for the numerator limit
-- statement:
--   For |q|<1, the bilateral theta series f(-q²,-q³) converges absolutely and equals (q²;q^5)_infinity(q³;q^5)_infinity(q^5;q^5)_infinity.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part I, Springer 2005, Chapter 10, Section 10.2, p. 242, eq. (10.2.5).

import Mathlib
import Definitions.hex_c6.hex_5f.Def_RamanujanLostNotebook_PartI_shared_qPochInf
import Definitions.hex_18.hex_45.Def_RamanujanLostNotebook_PartI_shared_ramanujanTheta
open scoped BigOperators

namespace RamanujanLostNotebook.PartI
theorem equation_10_2_5_c (q : ℂ) (hq : ‖q‖ < 1) :
    Summable (fun n : ℤ => (-(q ^ 2)) ^ (n * (n + 1) / 2).toNat *
      (-(q ^ 3)) ^ (n * (n - 1) / 2).toNat) ∧
    Multipliable (fun k : ℕ => 1 - q ^ 2 * (q ^ 5) ^ k) ∧
    Multipliable (fun k : ℕ => 1 - q ^ 3 * (q ^ 5) ^ k) ∧
    Multipliable (fun k : ℕ => 1 - q ^ 5 * (q ^ 5) ^ k) ∧
    ramanujanTheta (-(q ^ 2)) (-(q ^ 3)) =
      qPochInf (q ^ 2) (q ^ 5) * qPochInf (q ^ 3) (q ^ 5) *
        qPochInf (q ^ 5) (q ^ 5) := by sorry
end RamanujanLostNotebook.PartI
