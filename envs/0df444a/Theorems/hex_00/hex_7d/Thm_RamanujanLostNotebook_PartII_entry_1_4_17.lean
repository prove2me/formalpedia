-- Prove2me | Theorems.hex_00.hex_7d.Thm_RamanujanLostNotebook_PartII_entry_1_4_17
-- name    : RamanujanLostNotebook.PartII.entry_1_4_17
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-10-11T11:48:34.559372+00:00
-- url     : https://prove2.me/theorems/007dbd6c-e3fe-4770-a453-c8f1a4cad46a
-- title:
--   Symmetry with an integer denominator dilation
-- statement:
--   Differs from the printed source: the printed statement leaves implicit that the denominators `(-a q; q)_{nm}` and, after exchanging `a` and `b`, `(-b q; q)_{nm}` are nonzero; since `nm` is unbounded in `m`, we add hypotheses `ha` (`a q^{j+1} ≠ -1` for every `j ≥ 0`) and `hb` (`b q^{j+1} ≠ -1` for every `j ≥ 0`). Domain and representation adjustments above are ours; no Lean proof is claimed. All analytic parameters are complex. Entry 1.4.17 (unnumbered display, printed p. 22, lost notebook p. 30). For `‖q‖ < 1` and each positive integer `n`, write `F_n(a, b) = (-a q; q)_∞ ∑_{m ≥ 0} b^m q^{m(m+1)/2} / ((q; q)_m (-a q; q)_{nm})`. The printed claim that `F_n(a, b)` is symmetric in `a` and `b` is stated as the equation `F_n(a, b) = F_n(b, a)`, with both series asserted summable.
--
--   **Discrepancy from the printed source.** Differs from the printed source: the printed statement leaves implicit that the denominators `(-a q; q)_{nm}` and, after exchanging `a` and `b`, `(-b q; q)_{nm}` are nonzero; since `nm` is unbounded in `m`, we add hypotheses `ha` (`a q^{j+1} ≠ -1` for every `j ≥ 0`) and `hb` (`b q^{j+1} ≠ -1` for every `j ≥ 0`). Domain and representation adjustments above are ours; no Lean proof is claimed.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part II, Springer 2009, Chapter 1, Entry 1.4.17, p. 22, unnumbered display.

import Mathlib
import Definitions.hex_b6.hex_a7.Def_RamanujanLostNotebook_PartII_shared_qPoch
import Definitions.hex_df.hex_8c.Def_RamanujanLostNotebook_PartII_shared_qPochInf

namespace RamanujanLostNotebook.PartII
theorem entry_1_4_17 (a b q : ℂ) (n : ℕ) (hq : ‖q‖ < 1) (hn : 0 < n)
    (ha : ∀ j : ℕ, a * q ^ (j + 1) ≠ -1) (hb : ∀ j : ℕ, b * q ^ (j + 1) ≠ -1) :
    Summable (fun m : ℕ =>
      b ^ m * q ^ (m * (m + 1) / 2) / (qPoch q q m * qPoch (-a * q) q (n * m))) ∧
    Summable (fun m : ℕ =>
      a ^ m * q ^ (m * (m + 1) / 2) / (qPoch q q m * qPoch (-b * q) q (n * m))) ∧
    qPochInf (-a * q) q *
        (∑' m : ℕ, b ^ m * q ^ (m * (m + 1) / 2) / (qPoch q q m * qPoch (-a * q) q (n * m))) =
      qPochInf (-b * q) q *
        (∑' m : ℕ, a ^ m * q ^ (m * (m + 1) / 2) / (qPoch q q m * qPoch (-b * q) q (n * m))) := by sorry
end RamanujanLostNotebook.PartII
