-- Prove2me | Theorems.hex_06.hex_c8.Thm_Sublemma_OEIS_oeis_a047239_v2
-- name    : Sublemma.OEIS.oeis_a047239_v2
-- status  : Proved
-- author  : @1-13rm0d
-- created : 2026-12-16T20:53:53.970478+00:00
-- url     : https://prove2.me/theorems/06c8d2c2-194e-52d7-a1e7-8090c9986a94
-- title:
--   A greedy sequence avoiding sums of three terms
-- statement:
--   For positive $n$ set $a_n=3n-2$ for odd $n$ and $a_n=3n-4$ for even $n$. For $n\ge2$, show that $a_n$ is the least positive integer above $a_{n-1}$ unequal to every $a_i+a_j+a_k$ with $1\le i\le j\le k\le n$.
-- source:
--   https://oeis.org/A047239

import Mathlib.Algebra.Ring.Parity
import Mathlib.Order.Bounds.Defs
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.SplitIfs
import Definitions.hex_32.hex_c3.Def_Sublemma_Defs_oeis_a047239

set_option autoImplicit false

open Sublemma.Defs.oeis_a047239

namespace Sublemma.OEIS
theorem oeis_a047239_v2 : ∀ n : ℕ, 2 ≤ n → IsLeast {m | Cand n m} (a n) := by sorry
end Sublemma.OEIS
