-- Prove2me | Theorems.hex_28.hex_1e.Thm_RamanujanLostNotebook_PartII_entry_1_4_3
-- name    : RamanujanLostNotebook.PartII.entry_1_4_3
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-10-11T11:48:39.793596+00:00
-- url     : https://prove2.me/theorems/281ecad7-03e8-4910-bdca-4620f9d0970a
-- title:
--   Linear series and a quadratic companion
-- statement:
--   All analytic parameters are complex. Entry 1.4.3, printed p. 14 / PDF p. 25; lost notebook p. 12. For `|q| < 1`, `|a q| < 1`, `|b| < 1`: `∑_{n ≥ 0} a^n q^n / ((q; q)_n (b q; q^2)_n) = 1/((a q; q)_∞ (b q; q^2)_∞) · ∑_{n ≥ 0} (-1)^n (a q; q)_{2n} b^n q^{n^2} / (q^2; q^2)_n`, both series converging. All denominators are nonzero under the printed bounds, so no hypothesis is added.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part II, Springer 2009, Chapter 1, Entry 1.4.3, p. 14, unnumbered display.

import Mathlib
import Definitions.hex_b6.hex_a7.Def_RamanujanLostNotebook_PartII_shared_qPoch
import Definitions.hex_df.hex_8c.Def_RamanujanLostNotebook_PartII_shared_qPochInf

namespace RamanujanLostNotebook.PartII
theorem entry_1_4_3 (a b q : ℂ) (hq : ‖q‖ < 1) (haq : ‖a * q‖ < 1) (hb : ‖b‖ < 1) :
    Summable (fun n : ℕ => a ^ n * q ^ n / (qPoch q q n * qPoch (b * q) (q ^ 2) n)) ∧
      Summable (fun n : ℕ => (-1 : ℂ) ^ n * qPoch (a * q) q (2 * n) * b ^ n * q ^ (n ^ 2) /
        qPoch (q ^ 2) (q ^ 2) n) ∧
      (∑' n : ℕ, a ^ n * q ^ n / (qPoch q q n * qPoch (b * q) (q ^ 2) n)) =
        1 / (qPochInf (a * q) q * qPochInf (b * q) (q ^ 2)) *
          (∑' n : ℕ, (-1 : ℂ) ^ n * qPoch (a * q) q (2 * n) * b ^ n * q ^ (n ^ 2) /
            qPoch (q ^ 2) (q ^ 2) n) := by sorry
end RamanujanLostNotebook.PartII
