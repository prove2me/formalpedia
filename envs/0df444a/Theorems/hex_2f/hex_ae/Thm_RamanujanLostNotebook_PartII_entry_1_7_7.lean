-- Prove2me | Theorems.hex_2f.hex_ae.Thm_RamanujanLostNotebook_PartII_entry_1_7_7
-- name    : RamanujanLostNotebook.PartII.entry_1_7_7
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-10-11T11:49:07.990193+00:00
-- url     : https://prove2.me/theorems/2fae0a70-a89f-4ea7-99b6-55ccce952d26
-- title:
--   General theta from a shifted Lambert series
-- statement:
--   All analytic parameters are complex. Entry 1.7.7 (printed p. 33, lost notebook p. 35). For `‖q‖ < 1`, `Σ_{n≥0} (-1)^n q^{(n+1)(n+2)/2} / ((q; q)_n (1 - q^{2n+1})) = q f(q, q^7)`, with `f(a, b)` from (1.4.8) (`ramanujanTheta`). Summability of the series is part of the conclusion; `1 - q^{2n+1} ≠ 0` for `‖q‖ < 1`.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part II, Springer 2009, Chapter 1, Entry 1.7.7, p. 33, unnumbered display.

import Mathlib
import Definitions.hex_b6.hex_a7.Def_RamanujanLostNotebook_PartII_shared_qPoch
import Definitions.hex_85.hex_5c.Def_RamanujanLostNotebook_PartII_shared_ramanujanTheta

namespace RamanujanLostNotebook.PartII
theorem entry_1_7_7 (q : ℂ) (hq : ‖q‖ < 1) :
    Summable (fun n : ℕ => (-1 : ℂ) ^ n * q ^ ((n + 1) * (n + 2) / 2) /
      (qPoch q q n * (1 - q ^ (2 * n + 1)))) ∧
    (∑' n : ℕ, (-1 : ℂ) ^ n * q ^ ((n + 1) * (n + 2) / 2) /
        (qPoch q q n * (1 - q ^ (2 * n + 1)))) =
      q * ramanujanTheta q (q ^ 7) := by sorry
end RamanujanLostNotebook.PartII
