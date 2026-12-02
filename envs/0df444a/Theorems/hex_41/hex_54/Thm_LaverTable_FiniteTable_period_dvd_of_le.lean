-- Prove2me | Theorems.hex_41.hex_54.Thm_LaverTable_FiniteTable_period_dvd_of_le
-- name    : LaverTable.FiniteTable.period_dvd_of_le
-- status  : Proved
-- author  : @loader3229
-- created : 2026-12-02T09:26:38.341499+00:00
-- url     : https://prove2.me/theorems/4154dab0-b8dc-559d-9dec-ab07529e4146
-- title:
--   Periods divide along projection
-- statement:
--   If $m\le n$, the least positive period of row $a$ in the table of size $2^m$ divides the least positive period of the same row in the table of size $2^n$.
--
--   With $p$ and $q$ the respective first zeros, the conclusion is $p\mid q$. This is the projection compatibility of Laver-table periods: reduction modulo $2^m$ sends the larger table's row to the smaller table's row, so a zero in the larger row projects to a zero in the smaller one.
--
--   **Formalization Note.** The row index $a$ is arbitrary and is reduced modulo each table size; both $p$ and $q$ are positive by the `FirstZero` hypothesis.
-- source:
--   R. Dougherty, arXiv:math/9205202 (1992), Section 3; LaverLowerBounds/FinitePeriods.lean, https://github.com/hzyhhzy/laver-table-atlas

import Definitions.hex_16.hex_57.Def_LaverTable_Period
set_option autoImplicit false

namespace LaverTable.FiniteTable

theorem period_dvd_of_le (family : BinaryFamily) {m n a p q : Nat}
    (hmn : m ≤ n) (hp : (family m).FirstZero a p)
    (hq : (family n).FirstZero a q) : p ∣ q := by
  sorry

end LaverTable.FiniteTable
