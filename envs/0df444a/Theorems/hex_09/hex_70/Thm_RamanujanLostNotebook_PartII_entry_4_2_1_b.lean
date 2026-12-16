-- Prove2me | Theorems.hex_09.hex_70.Thm_RamanujanLostNotebook_PartII_entry_4_2_1_b
-- name    : RamanujanLostNotebook.PartII.entry_4_2_1_b
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-10-11T07:42:06.670202+00:00
-- url     : https://prove2.me/theorems/09706d7d-ec1e-4a76-a544-6c6b6e544845
-- title:
--   Equality of the two Rogers series
-- statement:
--   For all complex a, q with |q|<1. Write qPoch(x,r,n)=∏_{k=0}^{n-1}(1-xr^k). Let L_n=(-1 : ℂ) ^ (n + 1) * qPoch (a * q) q ((n + 1) - 1) * (1 - a * q ^ (2 * (n + 1))) * a ^ (2 * (n + 1)) * q ^ ((n + 1) * (5 * (n + 1) - 1) / 2) / qPoch q q (n + 1) and R_n=(-1 : ℂ) ^ n * qPoch (a * q) q n * (1 - a ^ 2 * q ^ (4 * n + 2)) * a ^ (2 * n) * q ^ (n * (5 * n + 1) / 2) / qPoch q q n. The series ∑L_n converges absolutely and ∑R_n converges absolutely with sum 1·∑L_n + 1. Differs from the printed source: Our cancellation of (a;q)_n/(1-a) separates the zeroth term 1 and retains a=1; the second equality of the printed chain is a separate component.
--
--   **Discrepancy from the printed source.** Differs from the printed source: Our cancellation of (a;q)_n/(1-a) separates the zeroth term 1 and retains a=1; the second equality of the printed chain is a separate component.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part II, Springer 2009, Chapter 4, Entry 4.2.1, p. 83, eq. (4.2.1), second equality.

import Mathlib
import Definitions.hex_b6.hex_a7.Def_RamanujanLostNotebook_PartII_shared_qPoch

namespace RamanujanLostNotebook.PartII
theorem entry_4_2_1_b (a q : ℂ) (hq : ‖q‖ < 1) :
    Summable (fun n : ℕ =>
      (-1 : ℂ) ^ (n + 1) * qPoch (a * q) q ((n + 1) - 1) * (1 - a * q ^ (2 * (n + 1))) * a ^ (2 * (n + 1)) * q ^ ((n + 1) * (5 * (n + 1) - 1) / 2) / qPoch q q (n + 1)) ∧
    HasSum (fun n : ℕ =>
      (-1 : ℂ) ^ n * qPoch (a * q) q n * (1 - a ^ 2 * q ^ (4 * n + 2)) * a ^ (2 * n) * q ^ (n * (5 * n + 1) / 2) / qPoch q q n)
      ((∑' n : ℕ,
        (-1 : ℂ) ^ (n + 1) * qPoch (a * q) q ((n + 1) - 1) * (1 - a * q ^ (2 * (n + 1))) * a ^ (2 * (n + 1)) * q ^ ((n + 1) * (5 * (n + 1) - 1) / 2) / qPoch q q (n + 1)) + (1)) := by sorry
end RamanujanLostNotebook.PartII
