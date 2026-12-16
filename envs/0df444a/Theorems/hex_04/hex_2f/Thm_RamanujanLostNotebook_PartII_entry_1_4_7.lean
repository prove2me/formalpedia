-- Prove2me | Theorems.hex_04.hex_2f.Thm_RamanujanLostNotebook_PartII_entry_1_4_7
-- name    : RamanujanLostNotebook.PartII.entry_1_4_7
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-10-11T11:48:32.815978+00:00
-- url     : https://prove2.me/theorems/042f996b-ca23-4aa0-8ed4-8cd01bc5248d
-- title:
--   Shifted quadratic decomposition
-- statement:
--   All analytic parameters are complex. Entry 1.4.7, printed p. 16 / PDF p. 27; lost notebook p. 16. For `|q| < 1` and every complex `a`: `(-a q; q)_∞/(-q; q)_∞ · ∑_{n ≥ 0} (a q; q)_n q^{n(n+1)} / (q^2; q^2)_n = ∑_{n ≥ 0} (a^2 q^2; q^2)_n (-q)^{n(n+1)/2} / (-q; -q)_n + a ∑_{n ≥ 0} (-1)^n (a^2 q^2; q^2)_{2n} q^{2n^2+4n+1} / (q^4; q^4)_n`, all three series converging (each has a Gaussian factor, so no bound on `a` is needed). All denominators are nonzero for `|q| < 1`; no hypothesis is added.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part II, Springer 2009, Chapter 1, Entry 1.4.7, p. 16, unnumbered display.

import Mathlib
import Definitions.hex_b6.hex_a7.Def_RamanujanLostNotebook_PartII_shared_qPoch
import Definitions.hex_df.hex_8c.Def_RamanujanLostNotebook_PartII_shared_qPochInf

namespace RamanujanLostNotebook.PartII
theorem entry_1_4_7 (a q : ℂ) (hq : ‖q‖ < 1) :
    Summable (fun n : ℕ => qPoch (a * q) q n * q ^ (n * (n + 1)) / qPoch (q ^ 2) (q ^ 2) n) ∧
      Summable (fun n : ℕ => qPoch (a ^ 2 * q ^ 2) (q ^ 2) n *
        (-q) ^ (n * (n + 1) / 2) / qPoch (-q) (-q) n) ∧
      Summable (fun n : ℕ => (-1 : ℂ) ^ n * qPoch (a ^ 2 * q ^ 2) (q ^ 2) (2 * n) *
        q ^ (2 * n ^ 2 + 4 * n + 1) / qPoch (q ^ 4) (q ^ 4) n) ∧
      qPochInf (-(a * q)) q / qPochInf (-q) q *
          (∑' n : ℕ, qPoch (a * q) q n * q ^ (n * (n + 1)) / qPoch (q ^ 2) (q ^ 2) n) =
        (∑' n : ℕ, qPoch (a ^ 2 * q ^ 2) (q ^ 2) n *
            (-q) ^ (n * (n + 1) / 2) / qPoch (-q) (-q) n) +
          a * (∑' n : ℕ, (-1 : ℂ) ^ n * qPoch (a ^ 2 * q ^ 2) (q ^ 2) (2 * n) *
            q ^ (2 * n ^ 2 + 4 * n + 1) / qPoch (q ^ 4) (q ^ 4) n) := by sorry
end RamanujanLostNotebook.PartII
