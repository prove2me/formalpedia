-- Prove2me | Theorems.hex_0e.hex_0b.Thm_RamanujanLostNotebook_PartII_entry_1_7_1
-- name    : RamanujanLostNotebook.PartII.entry_1_7_1
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-10-11T11:49:00.358168+00:00
-- url     : https://prove2.me/theorems/0e0bf245-9d46-42e0-952b-de8ea1b2d2e1
-- title:
--   Partial-theta and product-weighted series equality
-- statement:
--   Differs from the printed source: the printed statement leaves implicit the nonvanishing of the denominators `(-aq; q)_n`, i.e. `a q^{j+1} ≠ -1` for all `j ≥ 0`; we add it as hypothesis `ha`. (`(q; q^2)_∞` and `(q; q^2)_{n+1}` are nonzero for `‖q‖ < 1`.) Domain and representation adjustments above are ours; no Lean proof is claimed. All analytic parameters are complex. Entry 1.7.1 (printed p. 28, lost notebook p. 5). For `‖q‖ < 1` and any complex `a`, `Σ_{n≥0} (-a; q)_{2n+1} q^{2n+1} / (q; q^2)_{n+1} + Σ_{n≥0} (-a)^n q^{n(n+1)/2} = (-aq; q)_∞ / (q; q^2)_∞ · Σ_{n≥0} (-a)^n q^{n(n+1)/2} / (-aq; q)_n`. Under the stated denominator exclusions, all three series converge (the first like `q^(2*n)`, the others with a quadratic exponent); summability is part of the conclusion.
--
--   **Discrepancy from the printed source.** Differs from the printed source: the printed statement leaves implicit the nonvanishing of the denominators `(-aq; q)_n`, i.e. `a q^{j+1} ≠ -1` for all `j ≥ 0`; we add it as hypothesis `ha`. (`(q; q^2)_∞` and `(q; q^2)_{n+1}` are nonzero for `‖q‖ < 1`.) Domain and representation adjustments above are ours; no Lean proof is claimed.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part II, Springer 2009, Chapter 1, Entry 1.7.1, p. 28, unnumbered display.

import Mathlib
import Definitions.hex_b6.hex_a7.Def_RamanujanLostNotebook_PartII_shared_qPoch
import Definitions.hex_df.hex_8c.Def_RamanujanLostNotebook_PartII_shared_qPochInf

namespace RamanujanLostNotebook.PartII
theorem entry_1_7_1 (a q : ℂ) (hq : ‖q‖ < 1) (ha : ∀ j : ℕ, a * q ^ (j + 1) ≠ -1) :
    Summable (fun n : ℕ => qPoch (-a) q (2 * n + 1) * q ^ (2 * n + 1) / qPoch q (q ^ 2) (n + 1)) ∧
    Summable (fun n : ℕ => (-a) ^ n * q ^ (n * (n + 1) / 2)) ∧
    Summable (fun n : ℕ => (-a) ^ n * q ^ (n * (n + 1) / 2) / qPoch (-a * q) q n) ∧
    (∑' n : ℕ, qPoch (-a) q (2 * n + 1) * q ^ (2 * n + 1) / qPoch q (q ^ 2) (n + 1)) +
        (∑' n : ℕ, (-a) ^ n * q ^ (n * (n + 1) / 2)) =
      qPochInf (-a * q) q / qPochInf q (q ^ 2) *
        (∑' n : ℕ, (-a) ^ n * q ^ (n * (n + 1) / 2) / qPoch (-a * q) q n) := by sorry
end RamanujanLostNotebook.PartII
