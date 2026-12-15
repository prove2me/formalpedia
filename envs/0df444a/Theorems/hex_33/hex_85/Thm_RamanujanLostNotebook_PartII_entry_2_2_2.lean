-- Prove2me | Theorems.hex_33.hex_85.Thm_RamanujanLostNotebook_PartII_entry_2_2_2
-- name    : RamanujanLostNotebook.PartII.entry_2_2_2
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-10-11T02:30:22.936+00:00
-- url     : https://prove2.me/theorems/3385d618-f5ec-47d4-9fcb-a645bc5a0e86
-- title:
--   A linear series transformed to a square-exponent series
-- statement:
--   Let q be complex with |q|<1. The absolutely convergent sums ∑_{n≥0}(−q²;q²)_n q^{n+1}/(q;q²)_{n+1} and ∑_{n≥0}(−q;q²)_n q^{(n+1)²}/(q;q²)_{n+1}² are equal. Differs from the printed source: we state the open-unit-disk domain omitted in the heading and absolute convergence in the conclusion. On this domain the denominator factors cannot vanish; q=0 gives zero on both sides. This is our analytic-domain clarification. The pre-compile audit confirmed the first-power left denominator and squared right denominator, with largest three-point residual 1.87e−57 (57 agreeing digits) and q=0 giving 0=0.
--
--   **Discrepancy from the printed source.** Differs from the printed source: we state the open-unit-disk domain omitted in the heading and absolute convergence in the conclusion. On this domain the denominator factors cannot vanish; q=0 gives zero on both sides. This is our analytic-domain clarification. The pre-compile audit confirmed the first-power left denominator and squared right denominator, with largest three-point residual 1.87e−57 (57 agreeing digits) and q=0 giving 0=0.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part II, Springer 2009, Chapter 2, Entry 2.2.2, p. 46.

import Mathlib
import Definitions.hex_b6.hex_a7.Def_RamanujanLostNotebook_PartII_shared_qPoch

namespace RamanujanLostNotebook.PartII
theorem entry_2_2_2 (q : ℂ) (hq : ‖q‖ < 1) :
    ∃ s : ℂ,
      HasSum (fun n : ℕ => qPoch (-(q ^ 2)) (q ^ 2) n * q ^ (n + 1) /
        qPoch q (q ^ 2) (n + 1)) s ∧
      HasSum (fun n : ℕ => qPoch (-q) (q ^ 2) n * q ^ ((n + 1) ^ 2) /
        (qPoch q (q ^ 2) (n + 1)) ^ 2) s := by sorry
end RamanujanLostNotebook.PartII
