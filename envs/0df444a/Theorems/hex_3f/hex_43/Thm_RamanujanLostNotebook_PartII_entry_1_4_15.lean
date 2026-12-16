-- Prove2me | Theorems.hex_3f.hex_43.Thm_RamanujanLostNotebook_PartII_entry_1_4_15
-- name    : RamanujanLostNotebook.PartII.entry_1_4_15
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-10-11T11:50:31.513769+00:00
-- url     : https://prove2.me/theorems/3f4335e2-5687-48ac-a5a8-83cff090a89b
-- title:
--   Shifted fourth-base product decomposition
-- statement:
--   All analytic parameters are complex. Entry 1.4.15 (unnumbered display, printed p. 20, lost notebook p. 11). For `‖q‖ < 1` and every complex `a`, `(q^2; q^4)_∞ ∑_{n ≥ 0} (a q^2; q^2)_n q^{(n+1)(n+2)/2} / (q; q)_n = (a q^4; q^4)_∞ ∑_{n ≥ 0} (a q^2; q^4)_n q^{4n^2+4n+1} / (q^2; q^2)_{2n} + (a q^2; q^4)_∞ ∑_{n ≥ 0} (a q^4; q^4)_n q^{4n^2+8n+4} / (q^2; q^2)_{2n+1}`. No denominator involves `a`; all three series are asserted summable.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part II, Springer 2009, Chapter 1, Entry 1.4.15, p. 20, unnumbered display.

import Mathlib
import Definitions.hex_b6.hex_a7.Def_RamanujanLostNotebook_PartII_shared_qPoch
import Definitions.hex_df.hex_8c.Def_RamanujanLostNotebook_PartII_shared_qPochInf

namespace RamanujanLostNotebook.PartII
theorem entry_1_4_15 (a q : ℂ) (hq : ‖q‖ < 1) :
    Summable (fun n : ℕ =>
      qPoch (a * q ^ 2) (q ^ 2) n * q ^ ((n + 1) * (n + 2) / 2) / qPoch q q n) ∧
    Summable (fun n : ℕ =>
      qPoch (a * q ^ 2) (q ^ 4) n * q ^ (4 * n ^ 2 + 4 * n + 1) /
        qPoch (q ^ 2) (q ^ 2) (2 * n)) ∧
    Summable (fun n : ℕ =>
      qPoch (a * q ^ 4) (q ^ 4) n * q ^ (4 * n ^ 2 + 8 * n + 4) /
        qPoch (q ^ 2) (q ^ 2) (2 * n + 1)) ∧
    qPochInf (q ^ 2) (q ^ 4) *
        (∑' n : ℕ, qPoch (a * q ^ 2) (q ^ 2) n * q ^ ((n + 1) * (n + 2) / 2) / qPoch q q n) =
      qPochInf (a * q ^ 4) (q ^ 4) *
          (∑' n : ℕ, qPoch (a * q ^ 2) (q ^ 4) n * q ^ (4 * n ^ 2 + 4 * n + 1) /
            qPoch (q ^ 2) (q ^ 2) (2 * n)) +
        qPochInf (a * q ^ 2) (q ^ 4) *
          (∑' n : ℕ, qPoch (a * q ^ 4) (q ^ 4) n * q ^ (4 * n ^ 2 + 8 * n + 4) /
            qPoch (q ^ 2) (q ^ 2) (2 * n + 1)) := by sorry
end RamanujanLostNotebook.PartII
