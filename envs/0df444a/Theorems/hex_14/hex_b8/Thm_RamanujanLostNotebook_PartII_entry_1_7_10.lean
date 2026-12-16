-- Prove2me | Theorems.hex_14.hex_b8.Thm_RamanujanLostNotebook_PartII_entry_1_7_10
-- name    : RamanujanLostNotebook.PartII.entry_1_7_10
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-10-11T11:48:55.146103+00:00
-- url     : https://prove2.me/theorems/14b8e0ac-1f27-433d-acc7-d1d5293c3774
-- title:
--   Reciprocal triangular theta
-- statement:
--   All analytic parameters are complex. Entry 1.7.10, (1.7.18) (printed p. 36, lost notebook p. 3). For `‖q‖ < 1`, `Σ_{n≥0} (-1)^n (q; q^2)_n q^{n^2} / (q^2; q^2)_n^2 = 1 / ψ(q)`, with `ψ` from (1.4.10) (`thetaPsi`). Summability of the series is part of the conclusion; `ψ(q) ≠ 0` for `‖q‖ < 1` by its product form, so no hypothesis is added. The book notes that this entry coincides with Entry 4.2.6.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part II, Springer 2009, Chapter 1, Entry 1.7.10, p. 36, eq. (1.7.18).

import Mathlib
import Definitions.hex_b6.hex_a7.Def_RamanujanLostNotebook_PartII_shared_qPoch
import Definitions.hex_6d.hex_49.Def_RamanujanLostNotebook_PartII_shared_thetaPsi

namespace RamanujanLostNotebook.PartII
theorem entry_1_7_10 (q : ℂ) (hq : ‖q‖ < 1) :
    Summable (fun n : ℕ => (-1 : ℂ) ^ n * qPoch q (q ^ 2) n * q ^ (n ^ 2) /
      qPoch (q ^ 2) (q ^ 2) n ^ 2) ∧
    (∑' n : ℕ, (-1 : ℂ) ^ n * qPoch q (q ^ 2) n * q ^ (n ^ 2) /
        qPoch (q ^ 2) (q ^ 2) n ^ 2) =
      1 / thetaPsi q := by sorry
end RamanujanLostNotebook.PartII
