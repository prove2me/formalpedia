-- Prove2me | Theorems.hex_27.hex_96.Thm_RamanujanLostNotebook_PartII_entry_1_6_1
-- name    : RamanujanLostNotebook.PartII.entry_1_6_1
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-10-11T11:48:50.571267+00:00
-- url     : https://prove2.me/theorems/279667a8-a795-4aad-82ab-da8f9e087c00
-- title:
--   Gaussian parameter transformation
-- statement:
--   Differs from the printed source: the printed statement allows any complex `a`, but its right side contains `b/a`; we add `a ≠ 0` as hypothesis `ha0` (the value at `a = 0` would need the polynomial reading `(b/a;q)_n a^n = ∏_{k<n} (a - b q^k)`, which is not the printed expression). It also leaves implicit that the denominators `1 - a q^{j+1}` (j ≥ 0) are nonzero; we add this as hypothesis `ha`. Domain and representation adjustments above are ours; no Lean proof is claimed. All analytic parameters are complex. Entry 1.6.1 (printed p. 24 / PDF p. 35; lost notebook p. 362): for complex `a ≠ 0`, `b` and `‖q‖ < 1`, `(aq;q)_∞ ∑ b^n q^{n^2}/((q;q)_n (aq;q)_n) = ∑ (-1)^n (b/a;q)_n a^n q^{n(n+1)/2}/(q;q)_n`, both series converging.
--
--   **Discrepancy from the printed source.** Differs from the printed source: the printed statement allows any complex `a`, but its right side contains `b/a`; we add `a ≠ 0` as hypothesis `ha0` (the value at `a = 0` would need the polynomial reading `(b/a;q)_n a^n = ∏_{k<n} (a - b q^k)`, which is not the printed expression). It also leaves implicit that the denominators `1 - a q^{j+1}` (j ≥ 0) are nonzero; we add this as hypothesis `ha`. Domain and representation adjustments above are ours; no Lean proof is claimed.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part II, Springer 2009, Chapter 1, Entry 1.6.1, p. 24, unnumbered display.

import Mathlib
import Definitions.hex_b6.hex_a7.Def_RamanujanLostNotebook_PartII_shared_qPoch
import Definitions.hex_df.hex_8c.Def_RamanujanLostNotebook_PartII_shared_qPochInf

namespace RamanujanLostNotebook.PartII
theorem entry_1_6_1 (a b q : ℂ) (hq : ‖q‖ < 1) (ha0 : a ≠ 0)
    (ha : ∀ j : ℕ, a * q ^ (j + 1) ≠ 1) :
    Summable (fun n : ℕ => b ^ n * q ^ (n ^ 2) / (qPoch q q n * qPoch (a * q) q n)) ∧
    Summable (fun n : ℕ => (-1 : ℂ) ^ n * qPoch (b / a) q n * a ^ n * q ^ (n * (n + 1) / 2) /
      qPoch q q n) ∧
    qPochInf (a * q) q * (∑' n : ℕ, b ^ n * q ^ (n ^ 2) / (qPoch q q n * qPoch (a * q) q n)) =
      (∑' n : ℕ, (-1 : ℂ) ^ n * qPoch (b / a) q n * a ^ n * q ^ (n * (n + 1) / 2) /
        qPoch q q n) := by sorry
end RamanujanLostNotebook.PartII
