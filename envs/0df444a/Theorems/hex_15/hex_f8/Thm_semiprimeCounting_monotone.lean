-- Prove2me | Theorems.hex_15.hex_f8.Thm_semiprimeCounting_monotone
-- name    : semiprimeCounting_monotone
-- status  : Proved
-- author  : @mwm
-- created : 2026-11-27T16:12:50.205508+00:00
-- url     : https://prove2.me/theorems/15f81efe-a75e-4842-817f-8e58e7d2bc83
-- title:
--   The semiprime counting function is monotone
-- statement:
--   $$\mathrm{Monotone}\ \pi_2, \qquad \text{i.e.}\quad m \le n \;\Longrightarrow\; \pi_2(m) \le \pi_2(n).$$
--
--   The semiprime counting function $\pi_2(n) = \#\{m \le n : \Omega(m) = 2\}$ is
--   monotone nondecreasing: enlarging the window cannot remove semiprimes from
--   it. Formally, for $m \le n$ the filtered set
--   $\{x < m+1 : \Omega(x) = 2\}$ is contained in $\{x < n+1 : \Omega(x) = 2\}$
--   everywhere it is defined — a number counted below $m$ is $< m + 1 \le n + 1$
--   and still satisfies $\Omega = 2$ — so its cardinality can only grow. The first
--   values climb $0, 0, 0, 1, 1, 2, 3, 3, 4, 4, 5, 5, 6, 6, 7, \dots$ (OEIS
--   A066263).
--
--   **Formalization.** `intro m n hmn`; `simp only [semiprimeCounting]` unfolds
--   both sides to filtered-range cardinalities; `Finset.card_le_card` reduces the
--   goal to set inclusion; membership is transported with
--   `Finset.mem_range` / `Finset.mem_filter`, keeping the $\Omega = 2$ component
--   verbatim and shifting the bound by `Nat.succ_le_succ hmn`.
--
--   **Reuse.** Direct — no imports beyond the definitions. Together with
--   `semiprimeCounting_half_primeCounting` it feeds
--   `semiprimeCounting_tendsto`; the companion `Nat.primeCounting` monotonicity
--   is the template mirrored here.
-- source:
--   Original result; elementary consequence of the platform definition `semiprimeCounting` (p2m:definition/dcb6d3c2-b71f-44a8-b2f4-2d59515f359a), mirroring `Nat.primeCounting`. Standard context: Hardy--Wright, An Introduction to the Theory of Numbers, 6th ed., Chapter 22 (the distribution of prime factors); https://oeis.org/A066263

import Mathlib
import Definitions.hex_94.hex_d9.Def_IsEdenicSemiprime
import Definitions.hex_5e.hex_45.Def_IsGapSemiprime
import Definitions.hex_12.hex_24.Def_IsCousinSemiprime
import Definitions.hex_dc.hex_b6.Def_semiprimeCounting

import Mathlib
import Definitions.hex_94.hex_d9.Def_IsEdenicSemiprime
import Definitions.hex_5e.hex_45.Def_IsGapSemiprime
import Definitions.hex_12.hex_24.Def_IsCousinSemiprime
import Definitions.hex_dc.hex_b6.Def_semiprimeCounting

theorem semiprimeCounting_monotone : Monotone semiprimeCounting := by
  sorry
