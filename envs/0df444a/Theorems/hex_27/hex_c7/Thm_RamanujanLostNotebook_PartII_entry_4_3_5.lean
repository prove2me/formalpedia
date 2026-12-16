-- Prove2me | Theorems.hex_27.hex_c7.Thm_RamanujanLostNotebook_PartII_entry_4_3_5
-- name    : RamanujanLostNotebook.PartII.entry_4_3_5
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-10-11T07:41:51.903884+00:00
-- url     : https://prove2.me/theorems/27c72ba7-b3b2-40b5-b2ab-5daa92b12e87
-- title:
--   Cleared second Bailey specialization
-- statement:
--   For all complex a, b, q with |q|<1. Write qPoch(x,r,n)=∏_{k=0}^{n-1}(1-xr^k); qPochInf(x,r)=∏_{k≥0}(1-xr^k); ch04ScaledPoch(b,x,r,n)=∏_{k=0}^{n-1}(b-xr^k). Let L_n=(-1 : ℂ) ^ n * ch04ScaledPoch b (a ^ 2 * q ^ 2) (q ^ 2) n * q ^ (n * (n + 1)) * qPochInf (-a * q ^ (2 * n + 2)) q / qPoch (q ^ 2) (q ^ 2) n and R_n=qPoch (a * q) q n * ch04ScaledPoch b (a ^ 2 * q ^ 2) (q ^ 2) n * (1 - a * q ^ (2 * n + 1)) * a ^ n * q ^ (n * (5 * n + 3) / 2) * qPochInf (b * q ^ (2 * n + 2)) (q ^ 2) / qPoch q q n. The series ∑L_n converges absolutely and ∑R_n converges absolutely with sum qPochInf (a * q) q·∑L_n. Differs from the printed source: Our statement multiplies the display by (a²q²;q²)_∞, replaces reciprocal-b blocks by finite polynomial products and splits negative-a and b products into shifted tails, retaining all complex a,b, including b=0.
--
--   **Discrepancy from the printed source.** Differs from the printed source: Our statement multiplies the display by (a²q²;q²)_∞, replaces reciprocal-b blocks by finite polynomial products and splits negative-a and b products into shifted tails, retaining all complex a,b, including b=0.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part II, Springer 2009, Chapter 4, Entry 4.3.5, p. 90.

import Mathlib
import Definitions.hex_e1.hex_fb.Def_RamanujanLostNotebook_PartII_ch04_ch04ScaledPoch
import Definitions.hex_b6.hex_a7.Def_RamanujanLostNotebook_PartII_shared_qPoch
import Definitions.hex_df.hex_8c.Def_RamanujanLostNotebook_PartII_shared_qPochInf

namespace RamanujanLostNotebook.PartII
theorem entry_4_3_5 (a b q : ℂ) (hq : ‖q‖ < 1) :
    Summable (fun n : ℕ =>
      (-1 : ℂ) ^ n * ch04ScaledPoch b (a ^ 2 * q ^ 2) (q ^ 2) n * q ^ (n * (n + 1)) * qPochInf (-a * q ^ (2 * n + 2)) q / qPoch (q ^ 2) (q ^ 2) n) ∧
    HasSum (fun n : ℕ =>
      qPoch (a * q) q n * ch04ScaledPoch b (a ^ 2 * q ^ 2) (q ^ 2) n * (1 - a * q ^ (2 * n + 1)) * a ^ n * q ^ (n * (5 * n + 3) / 2) * qPochInf (b * q ^ (2 * n + 2)) (q ^ 2) / qPoch q q n)
      ((qPochInf (a * q) q) * (∑' n : ℕ,
        (-1 : ℂ) ^ n * ch04ScaledPoch b (a ^ 2 * q ^ 2) (q ^ 2) n * q ^ (n * (n + 1)) * qPochInf (-a * q ^ (2 * n + 2)) q / qPoch (q ^ 2) (q ^ 2) n)) := by sorry
end RamanujanLostNotebook.PartII
