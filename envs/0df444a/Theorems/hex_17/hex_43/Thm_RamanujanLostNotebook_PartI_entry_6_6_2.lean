-- Prove2me | Theorems.hex_17.hex_43.Thm_RamanujanLostNotebook_PartI_entry_6_6_2
-- name    : RamanujanLostNotebook.PartI.entry_6_6_2
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-10-11T11:01:58.833883+00:00
-- url     : https://prove2.me/theorems/174331be-0af5-4858-b562-cc2e113385da
-- title:
--   Eleven terms of the least-zero asymptotics
-- statement:
--   Let q₀(a) be the least positive regular zero of F(a,q) in the analytic disk. For every displayed prefix 1≤N≤11 of the coefficient list [1,−1,2,−6,21,−79,311,−1266,5289,−22553,97763], q₀(a) equals ∑_{j=1}^N c_j/a^j+O(a^(−N−1)) as a→+∞. Existence, regularity and minimality of q₀(a) for sufficiently large a are included in the conclusion. Differs from the printed source: We encode exactly the eleven printed coefficients and O(a^(−N−1)) for each displayed prefix, not an unspecified all-orders continuation of the ellipsis. The book says the manuscript gave only ten terms; 97763 is the editors’ additional term. Independent pre-compile audit: All eleven coefficients independently extrapolate to the printed integers; the actual-zero conclusion prevents an empty-infimum shortcut.
--
--   **Discrepancy from the printed source.** We encode exactly the eleven printed coefficients and O(a^(−N−1)) for each displayed prefix, not an unspecified all-orders continuation of the ellipsis. The book says the manuscript gave only ten terms; 97763 is the editors’ additional term. Independent pre-compile audit: All eleven coefficients independently extrapolate to the printed integers; the actual-zero conclusion prevents an empty-infimum shortcut.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part I, Springer 2005, Chapter 6, Entry 6.6.2, p. 166, eq. (6.6.3).

import Mathlib
import Definitions.hex_fa.hex_45.Def_RamanujanLostNotebook_PartI_ch06_ch6Continuants
import Definitions.hex_fc.hex_55.Def_RamanujanLostNotebook_PartI_ch06_ch6HasCF
import Definitions.hex_4d.hex_d9.Def_RamanujanLostNotebook_PartI_ch06_ch6LeastZero
import Definitions.hex_34.hex_a8.Def_RamanujanLostNotebook_PartI_ch06_ch6RRDen
import Definitions.hex_90.hex_32.Def_RamanujanLostNotebook_PartI_ch06_ch6RRNum
import Definitions.hex_0e.hex_6b.Def_RamanujanLostNotebook_PartI_ch06_ch6Zero
import Definitions.hex_cf.hex_00.Def_RamanujanLostNotebook_PartI_ch06_ch6ZeroExpansion
import Definitions.hex_07.hex_a4.Def_RamanujanLostNotebook_PartI_shared_qPoch

namespace RamanujanLostNotebook.PartI
theorem entry_6_6_2  :
    ∃ A C : ℝ, 1 ≤ A ∧ 0 < C ∧ ∀ a : ℝ, A ≤ a →
      ch6LeastZero a (ch6Zero a) ∧ ∀ N : ℕ, 1 ≤ N → N ≤ 11 →
        |ch6Zero a - ch6ZeroExpansion a N| ≤ C / a ^ (N + 1) := by sorry
end RamanujanLostNotebook.PartI
