-- Prove2me | Theorems.hex_16.hex_70.Thm_RamanujanLostNotebook_PartII_entry_1_4_16
-- name    : RamanujanLostNotebook.PartII.entry_1_4_16
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-10-11T11:48:55.141993+00:00
-- url     : https://prove2.me/theorems/16706575-4217-4a22-9818-8ef6dcfa566d
-- title:
--   Euler-product quadratic decomposition
-- statement:
--   All analytic parameters are complex. Entry 1.4.16 (unnumbered display, printed p. 21, lost notebook p. 11). For `‖q‖ < 1` and every complex `a`, `(q; q^2)_∞ ∑_{n ≥ 0} (-1)^n (a q; q)_{2n} q^{n(n+1)} / (q^2; q^2)_n = (a q^2; q^2)_∞ ∑_{n ≥ 0} (a q; q^2)_n q^{2n^2+n} / (q; q)_{2n} - (a q; q^2)_∞ ∑_{n ≥ 0} (a q^2; q^2)_n q^{2n^2+3n+1} / (q; q)_{2n+1}`. No denominator involves `a`; all three series are asserted summable.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part II, Springer 2009, Chapter 1, Entry 1.4.16, p. 21, unnumbered display.

import Mathlib
import Definitions.hex_b6.hex_a7.Def_RamanujanLostNotebook_PartII_shared_qPoch
import Definitions.hex_df.hex_8c.Def_RamanujanLostNotebook_PartII_shared_qPochInf

namespace RamanujanLostNotebook.PartII
theorem entry_1_4_16 (a q : ℂ) (hq : ‖q‖ < 1) :
    Summable (fun n : ℕ =>
      (-1 : ℂ) ^ n * qPoch (a * q) q (2 * n) * q ^ (n * (n + 1)) / qPoch (q ^ 2) (q ^ 2) n) ∧
    Summable (fun n : ℕ => qPoch (a * q) (q ^ 2) n * q ^ (2 * n ^ 2 + n) / qPoch q q (2 * n)) ∧
    Summable (fun n : ℕ =>
      qPoch (a * q ^ 2) (q ^ 2) n * q ^ (2 * n ^ 2 + 3 * n + 1) / qPoch q q (2 * n + 1)) ∧
    qPochInf q (q ^ 2) *
        (∑' n : ℕ, (-1 : ℂ) ^ n * qPoch (a * q) q (2 * n) * q ^ (n * (n + 1)) /
          qPoch (q ^ 2) (q ^ 2) n) =
      qPochInf (a * q ^ 2) (q ^ 2) *
          (∑' n : ℕ, qPoch (a * q) (q ^ 2) n * q ^ (2 * n ^ 2 + n) / qPoch q q (2 * n)) -
        qPochInf (a * q) (q ^ 2) *
          (∑' n : ℕ, qPoch (a * q ^ 2) (q ^ 2) n * q ^ (2 * n ^ 2 + 3 * n + 1) /
            qPoch q q (2 * n + 1)) := by sorry
end RamanujanLostNotebook.PartII
