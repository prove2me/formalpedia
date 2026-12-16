-- Prove2me | Theorems.hex_1b.hex_f2.Thm_RamanujanLostNotebook_PartII_entry_1_7_19_symmetry
-- name    : RamanujanLostNotebook.PartII.entry_1_7_19_symmetry
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-10-11T11:49:12.82427+00:00
-- url     : https://prove2.me/theorems/1bf2199b-7a1c-4068-abba-df50979ff9db
-- title:
--   Symmetry of the product-weighted Gaussian G series
-- statement:
--   Differs from the printed source: the printed claim leaves implicit the nonvanishing of the denominators `(-b q; q)_n` and `(-a q; q)_n` of `G(a, b)` and `G(b, a)`, i.e. `1 + b q^{k+1} ≠ 0` and `1 + a q^{k+1} ≠ 0` for all `k`; we add them as hypotheses `hb` and `ha`. Domain and representation adjustments above are ours; no Lean proof is claimed. All analytic parameters are complex. Unnumbered claim after Entry 1.7.19 (printed p. 41, PDF p. 52), attributed to Ramanujan, lost notebook p. 42: Part II refers to Part I Entry 6.2.4 (printed p. 148 / PDF p. 156); the function is defined on that same page in Entry 6.2.3, where `G(a, b) = ∑_{n ≥ 0} a^n q^{n(n+1)/2} / ((q; q)_n (-b q; q)_n)` for `|q| < 1`, the function `(-b q; q)_∞ G(a, b)` is symmetric in `a` and `b`. The series converges absolutely for all `a, b` once its denominators are nonzero.
--
--   **Discrepancy from the printed source.** Differs from the printed source: the printed claim leaves implicit the nonvanishing of the denominators `(-b q; q)_n` and `(-a q; q)_n` of `G(a, b)` and `G(b, a)`, i.e. `1 + b q^{k+1} ≠ 0` and `1 + a q^{k+1} ≠ 0` for all `k`; we add them as hypotheses `hb` and `ha`. Domain and representation adjustments above are ours; no Lean proof is claimed.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part II, Springer 2009, Chapter 1, Equation after Entry 1.7.19, p. 41, unnumbered symmetry consequence.

import Mathlib
import Definitions.hex_b6.hex_a7.Def_RamanujanLostNotebook_PartII_shared_qPoch
import Definitions.hex_df.hex_8c.Def_RamanujanLostNotebook_PartII_shared_qPochInf

namespace RamanujanLostNotebook.PartII
theorem entry_1_7_19_symmetry (a b q : ℂ) (hq : ‖q‖ < 1)
    (ha : ∀ k : ℕ, 1 + a * q ^ (k + 1) ≠ 0) (hb : ∀ k : ℕ, 1 + b * q ^ (k + 1) ≠ 0) :
    Summable (fun n : ℕ => a ^ n * q ^ (n * (n + 1) / 2) / (qPoch q q n * qPoch (-(b * q)) q n)) ∧
    Summable (fun n : ℕ => b ^ n * q ^ (n * (n + 1) / 2) / (qPoch q q n * qPoch (-(a * q)) q n)) ∧
    qPochInf (-(b * q)) q *
        (∑' n : ℕ, a ^ n * q ^ (n * (n + 1) / 2) / (qPoch q q n * qPoch (-(b * q)) q n)) =
      qPochInf (-(a * q)) q *
        (∑' n : ℕ, b ^ n * q ^ (n * (n + 1) / 2) / (qPoch q q n * qPoch (-(a * q)) q n)) := by sorry
end RamanujanLostNotebook.PartII
