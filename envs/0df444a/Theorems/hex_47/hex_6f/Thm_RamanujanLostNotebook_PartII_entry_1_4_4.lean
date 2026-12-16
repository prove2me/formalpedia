-- Prove2me | Theorems.hex_47.hex_6f.Thm_RamanujanLostNotebook_PartII_entry_1_4_4
-- name    : RamanujanLostNotebook.PartII.entry_1_4_4
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-10-11T11:48:33.814281+00:00
-- url     : https://prove2.me/theorems/476f16c7-f356-4794-a1df-0b7ca1e93324
-- title:
--   Even-index series transformation
-- statement:
--   All analytic parameters are complex. Entry 1.4.4, printed p. 14 / PDF p. 25; lost notebook p. 12. For `|q| < 1`, `|a| < 1`, `|b| < 1`: `∑_{n ≥ 0} a^n q^{2n} / ((q^2; q^2)_n (b q; q)_{2n}) = 1/((a q^2; q^2)_∞ (b q; q)_∞) · ∑_{n ≥ 0} (-1)^n (a q^2; q^2)_n b^n q^{n(n+1)/2} / (q; q)_n`, both series converging. All denominators are nonzero under the printed bounds, so no hypothesis is added.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part II, Springer 2009, Chapter 1, Entry 1.4.4, p. 14, unnumbered display.

import Mathlib
import Definitions.hex_b6.hex_a7.Def_RamanujanLostNotebook_PartII_shared_qPoch
import Definitions.hex_df.hex_8c.Def_RamanujanLostNotebook_PartII_shared_qPochInf

namespace RamanujanLostNotebook.PartII
theorem entry_1_4_4 (a b q : ℂ) (hq : ‖q‖ < 1) (ha : ‖a‖ < 1) (hb : ‖b‖ < 1) :
    Summable (fun n : ℕ => a ^ n * q ^ (2 * n) /
        (qPoch (q ^ 2) (q ^ 2) n * qPoch (b * q) q (2 * n))) ∧
      Summable (fun n : ℕ => (-1 : ℂ) ^ n * qPoch (a * q ^ 2) (q ^ 2) n * b ^ n *
        q ^ (n * (n + 1) / 2) / qPoch q q n) ∧
      (∑' n : ℕ, a ^ n * q ^ (2 * n) / (qPoch (q ^ 2) (q ^ 2) n * qPoch (b * q) q (2 * n))) =
        1 / (qPochInf (a * q ^ 2) (q ^ 2) * qPochInf (b * q) q) *
          (∑' n : ℕ, (-1 : ℂ) ^ n * qPoch (a * q ^ 2) (q ^ 2) n * b ^ n *
            q ^ (n * (n + 1) / 2) / qPoch q q n) := by sorry
end RamanujanLostNotebook.PartII
