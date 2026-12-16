-- Prove2me | Theorems.hex_18.hex_39.Thm_RamanujanLostNotebook_PartII_entry_4_2_14
-- name    : RamanujanLostNotebook.PartII.entry_4_2_14
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-10-11T07:42:03.853714+00:00
-- url     : https://prove2.me/theorems/18392f26-521c-4698-854f-e902931d5a01
-- title:
--   Signed theta sum over psi
-- statement:
--   For all complex q with |q|<1. Write qPoch(x,r,n)=∏_{k=0}^{n-1}(1-xr^k); thetaPsi(z)=∑_{j≥0}z^{j(j+1)/2}. Let L_n=(-1 : ℂ) ^ n * q ^ (3 * n ^ 2 + 2 * n) * (1 + q ^ (2 * n + 1)) and R_n=(-1 : ℂ) ^ n * qPoch q (q ^ 2) n * q ^ (n * (n + 2)) / (qPoch (q ^ 2) (q ^ 2) n) ^ 2. The series ∑L_n converges absolutely and ∑R_n converges absolutely with sum 1 / thetaPsi q·∑L_n. The denominator thetaPsi q is nonzero.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part II, Springer 2009, Chapter 4, Entry 4.2.14, p. 88.

import Mathlib
import Definitions.hex_b6.hex_a7.Def_RamanujanLostNotebook_PartII_shared_qPoch
import Definitions.hex_6d.hex_49.Def_RamanujanLostNotebook_PartII_shared_thetaPsi

namespace RamanujanLostNotebook.PartII
theorem entry_4_2_14 (q : ℂ) (hq : ‖q‖ < 1) :
    Summable (fun n : ℕ =>
      (-1 : ℂ) ^ n * q ^ (3 * n ^ 2 + 2 * n) * (1 + q ^ (2 * n + 1))) ∧
    thetaPsi q ≠ 0 ∧
    HasSum (fun n : ℕ =>
      (-1 : ℂ) ^ n * qPoch q (q ^ 2) n * q ^ (n * (n + 2)) / (qPoch (q ^ 2) (q ^ 2) n) ^ 2)
      ((1 / thetaPsi q) * (∑' n : ℕ,
        (-1 : ℂ) ^ n * q ^ (3 * n ^ 2 + 2 * n) * (1 + q ^ (2 * n + 1)))) := by sorry
end RamanujanLostNotebook.PartII
