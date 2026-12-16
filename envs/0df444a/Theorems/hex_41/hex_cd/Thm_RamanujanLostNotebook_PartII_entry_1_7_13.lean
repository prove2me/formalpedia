-- Prove2me | Theorems.hex_41.hex_cd.Thm_RamanujanLostNotebook_PartII_entry_1_7_13
-- name    : RamanujanLostNotebook.PartII.entry_1_7_13
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-10-11T11:49:20.13608+00:00
-- url     : https://prove2.me/theorems/41cdd996-cf2f-4e90-a7f1-6103a88be842
-- title:
--   Phi quotient from a square-exponent series
-- statement:
--   All analytic parameters are complex. Entry 1.7.13 (printed p. 37, PDF p. 48; notebook p. 35). For `‖q‖ < 1`, `∑_{n ≥ 0} (-q^2; q^2)_n q^{n^2} / (q; q)_{2n+1} = φ(-q^2) / φ(-q)`, with `φ(-q)` from (1.4.9); the book's `φ(-q)` is `thetaPhi (-q)` and `φ(-q^2)` is `thetaPhi (-(q ^ 2))`. No denominator hypothesis is added: `(q; q)_{2n+1}` and `φ(-q) = (q; q)_∞ / (-q; q)_∞` cannot vanish for `‖q‖ < 1`.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part II, Springer 2009, Chapter 1, Entry 1.7.13, p. 37, unnumbered display.

import Mathlib
import Definitions.hex_b6.hex_a7.Def_RamanujanLostNotebook_PartII_shared_qPoch
import Definitions.hex_14.hex_22.Def_RamanujanLostNotebook_PartII_shared_thetaPhi

namespace RamanujanLostNotebook.PartII
theorem entry_1_7_13 (q : ℂ) (hq : ‖q‖ < 1) :
    Summable (fun n : ℕ => qPoch (-(q ^ 2)) (q ^ 2) n * q ^ (n ^ 2) / qPoch q q (2 * n + 1)) ∧
    (∑' n : ℕ, qPoch (-(q ^ 2)) (q ^ 2) n * q ^ (n ^ 2) / qPoch q q (2 * n + 1)) =
      thetaPhi (-(q ^ 2)) / thetaPhi (-q) := by sorry
end RamanujanLostNotebook.PartII
