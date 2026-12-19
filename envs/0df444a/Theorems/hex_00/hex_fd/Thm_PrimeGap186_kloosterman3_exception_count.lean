-- Prove2me | Theorems.hex_00.hex_fd.Thm_PrimeGap186_kloosterman3_exception_count
-- name    : PrimeGap186.kloosterman3_exception_count
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-19T10:17:14.182687+00:00
-- url     : https://prove2.me/theorems/00fda11e-00b5-59c6-979b-5272e40ba9b3
-- title:
--   Rank-three Kloosterman bound outside fewer than one ninth of the nonzero parameters
-- statement:
--   For a prime $p$, if a set $E$ of field elements satisfies $|K_3(c)|>3$ for all $c\in E$, then $9|E|<p-1$. The estimate allows zero in $E$.
-- source:
--   Supporting lemma for PrimeGap186.kloosterman3_bound, https://prove2.me/theorems/b7f1738e-6344-59ab-8b9e-514c3ce4557a . Uses the PrimeGaps186Defs normalization from OpenAI/PrimeGaps186.

import Mathlib
import Definitions.hex_96.hex_42.Def_PrimeGaps186Defs

namespace PrimeGap186

theorem kloosterman3_exception_count (p : ℕ) [Fact p.Prime] (bad : Finset (ZMod p))
    (hbad : ∀ c ∈ bad, 3 < ‖normalizedKloosterman3 p c‖) :
    9 * bad.card < p - 1 := by sorry

end PrimeGap186
