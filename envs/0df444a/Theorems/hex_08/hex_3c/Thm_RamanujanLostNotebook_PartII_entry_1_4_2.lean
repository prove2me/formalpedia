-- Prove2me | Theorems.hex_08.hex_3c.Thm_RamanujanLostNotebook_PartII_entry_1_4_2
-- name    : RamanujanLostNotebook.PartII.entry_1_4_2
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-10-11T11:48:30.631982+00:00
-- url     : https://prove2.me/theorems/083ca2e1-42f6-4c9e-9802-bc7b952a3402
-- title:
--   Pair-product transformation
-- statement:
--   Differs from the printed source: the printed statement leaves implicit that the denominators `(a q; q^2)_{n+1}` do not vanish; we add this as hypothesis `ha` (`a q^{2j+1} ≠ 1` for all `j ≥ 0`). The nonvanishing of `(-b q; q)_{2n+1}` already follows from `|b q| < 1`. Domain and representation adjustments above are ours; no Lean proof is claimed. All analytic parameters are complex. Entry 1.4.2, printed p. 14 / PDF p. 25; lost notebook p. 3. For `|q| < 1` and `|b q| < 1`: `(q; q^2)_∞ (a q; q^2)_∞ ∑_{n ≥ 0} (-q; q)_n (-b q; q)_n q^n / (a q; q^2)_{n+1} = (-b q; q)_∞ ∑_{n ≥ 0} (q; q^2)_n (a q; q^2)_n q^{2n} / (-b q; q)_{2n+1}`, both series converging; `a` is unrestricted in the source.
--
--   **Discrepancy from the printed source.** Differs from the printed source: the printed statement leaves implicit that the denominators `(a q; q^2)_{n+1}` do not vanish; we add this as hypothesis `ha` (`a q^{2j+1} ≠ 1` for all `j ≥ 0`). The nonvanishing of `(-b q; q)_{2n+1}` already follows from `|b q| < 1`. Domain and representation adjustments above are ours; no Lean proof is claimed.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part II, Springer 2009, Chapter 1, Entry 1.4.2, p. 14, unnumbered display.

import Mathlib
import Definitions.hex_b6.hex_a7.Def_RamanujanLostNotebook_PartII_shared_qPoch
import Definitions.hex_df.hex_8c.Def_RamanujanLostNotebook_PartII_shared_qPochInf

namespace RamanujanLostNotebook.PartII
theorem entry_1_4_2 (a b q : ℂ) (hq : ‖q‖ < 1) (hbq : ‖b * q‖ < 1)
    (ha : ∀ j : ℕ, a * q ^ (2 * j + 1) ≠ 1) :
    Summable (fun n : ℕ => qPoch (-q) q n * qPoch (-(b * q)) q n /
        qPoch (a * q) (q ^ 2) (n + 1) * q ^ n) ∧
      Summable (fun n : ℕ => qPoch q (q ^ 2) n * qPoch (a * q) (q ^ 2) n /
        qPoch (-(b * q)) q (2 * n + 1) * q ^ (2 * n)) ∧
      qPochInf q (q ^ 2) * qPochInf (a * q) (q ^ 2) *
          (∑' n : ℕ, qPoch (-q) q n * qPoch (-(b * q)) q n /
            qPoch (a * q) (q ^ 2) (n + 1) * q ^ n) =
        qPochInf (-(b * q)) q *
          (∑' n : ℕ, qPoch q (q ^ 2) n * qPoch (a * q) (q ^ 2) n /
            qPoch (-(b * q)) q (2 * n + 1) * q ^ (2 * n)) := by sorry
end RamanujanLostNotebook.PartII
