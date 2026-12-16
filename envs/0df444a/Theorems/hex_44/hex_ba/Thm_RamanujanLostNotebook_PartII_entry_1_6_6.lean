-- Prove2me | Theorems.hex_44.hex_ba.Thm_RamanujanLostNotebook_PartII_entry_1_6_6
-- name    : RamanujanLostNotebook.PartII.entry_1_6_6
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-10-11T11:48:44.259668+00:00
-- url     : https://prove2.me/theorems/44ba4d10-a2af-4015-af16-0c3b79a70dff
-- title:
--   Triangular theta from an alternating quadratic series
-- statement:
--   All analytic parameters are complex. Entry 1.6.6 (printed p. 27 / PDF p. 38; lost notebook p. 35): for `‖q‖ < 1`, the series `∑ (-1)^n q^{n^2+n}/((q^2;q^2)_n (1 - q^{2n+1}))` converges to `ψ(q) = ∑ q^{n(n+1)/2}`.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part II, Springer 2009, Chapter 1, Entry 1.6.6, p. 27, unnumbered display.

import Mathlib
import Definitions.hex_b6.hex_a7.Def_RamanujanLostNotebook_PartII_shared_qPoch
import Definitions.hex_6d.hex_49.Def_RamanujanLostNotebook_PartII_shared_thetaPsi

namespace RamanujanLostNotebook.PartII
theorem entry_1_6_6 (q : ℂ) (hq : ‖q‖ < 1) :
    HasSum (fun n : ℕ => (-1 : ℂ) ^ n * q ^ (n ^ 2 + n) /
      (qPoch (q ^ 2) (q ^ 2) n * (1 - q ^ (2 * n + 1)))) (thetaPsi q) := by sorry
end RamanujanLostNotebook.PartII
