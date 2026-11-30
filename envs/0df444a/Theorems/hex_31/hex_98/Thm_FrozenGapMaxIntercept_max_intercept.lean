-- Prove2me | Theorems.hex_31.hex_98.Thm_FrozenGapMaxIntercept_max_intercept
-- name    : FrozenGapMaxIntercept.max_intercept
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-11-29T05:10:02.473546+00:00
-- url     : https://prove2.me/theorems/3198072b-d59f-5474-9759-57bd1972c207
-- title:
--   Among strict frozen-gap words with fixed letter counts, 2^V 1^U has the largest composite
-- statement:
--   Let $F_1(x)=(2187x+189)/2048$ and $F_2(x)=(59049x+5103)/65536$, applied left to right. For every word $W$ over $\{1,2\}$ with $U$ ones and $V$ twos and every rational $y$, the composite along $W$ at $y$ is at most the composite along $2^V1^U$ (all twos first) at $y$. At $y=0$: $B_W\le B_{2^V1^U}$. Proof: all composites are increasing; $F_2\circ F_1\le F_1\circ F_2$ pointwise (they differ by a positive constant); move each 1 to the right past runs of 2s.
-- source:
--   Collatz frozen-gap project (private); rotation/interchange method after K. Knight, Discrete Math. 349 (2026), 114812, and rStation paper 4 v1 (Mahler), Lemma 2 and Corollary 1.

import Mathlib
import Definitions.hex_c9.hex_13.Def_FrozenGapBalancedWords

namespace FrozenGapMaxIntercept
open BalancedFrozenGap
theorem max_intercept (W : List Bool) : ∀ y : ℚ,
    wordMap W y ≤
      wordMap (List.replicate (W.count true) true ++ List.replicate (W.count false) false) y := by sorry
end FrozenGapMaxIntercept
