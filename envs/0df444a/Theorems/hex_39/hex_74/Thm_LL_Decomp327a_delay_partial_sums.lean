-- Prove2me | Theorems.hex_39.hex_74.Thm_LL_Decomp327a_delay_partial_sums
-- name    : LL_Decomp327a.delay_partial_sums
-- status  : Proved
-- author  : @sthubbar
-- created : 2026-12-04T21:28:56.809157+00:00
-- url     : https://prove2.me/theorems/397472d6-b222-5399-8a7f-247a26f8dec9
-- title:
--   Partial sums of the odd and even delay functions
-- statement:
--   For every real $s$ and natural $N$: if $1\le s\le3$ then $\sum_{n<N,\ n\text{ odd}}f_n(s)\le2e^\gamma/s-1$, and if $2\le s\le4$ then $\sum_{0<n<N,\ n\text{ even}}f_n(s)\le1-2e^\gamma\log(s-1)/s$, where $f_n$ are the delay functions of the definition item and $\gamma$ is Euler's constant.
-- source:
--   Bordignon, Johnston and Starichkova, arXiv:2207.09452, page 6 displays 13 and 14, page 5 display 8

import Mathlib
import Definitions.hex_19.hex_af.Def_LL_Decomp327a_delayTerm

open Real Finset Classical

namespace LL_Decomp327a
theorem delay_partial_sums (s : ℝ) (N : ℕ) :
    (1 ≤ s → s ≤ 3 →
      (∑ n ∈ range N, if n % 2 = 1 then delayTerm n s else 0) ≤
        2 * exp eulerMascheroniConstant / s - 1) ∧
    (2 ≤ s → s ≤ 4 →
      (∑ n ∈ range N, if 0 < n ∧ n % 2 = 0 then delayTerm n s else 0) ≤
        1 - 2 * exp eulerMascheroniConstant * log (s - 1) / s) := by sorry
end LL_Decomp327a
