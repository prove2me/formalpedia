-- Prove2me | Theorems.hex_14.hex_aa.Thm_FrozenGapSingleBlockCollatz_single_block_no_fixed_point
-- name    : FrozenGapSingleBlockCollatz.single_block_no_fixed_point
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-11-29T04:54:58.718297+00:00
-- url     : https://prove2.me/theorems/14aa1f9a-124a-5788-87bf-5eecd8648526
-- title:
--   Strict frozen-gap macro words X^(k-1)Y with distinct equal-count blocks never close (k >= 3)
-- statement:
--   Let $F_1(x)=(2187x+189)/2048$ and $F_2(x)=(59049x+5103)/65536$. If $X\ne Y$ are words over $\{1,2\}$ with the same letter counts and $k\ge3$, then the composite along $X^{k-1}Y$ has no integer fixed point, at every block length. Proof: both blocks have slope $A$ and denominator $D$; intercepts satisfy $0\le B<D^2$, so $|B_Y-B_X|<D^2\le D^2+DA+A^2\le S_k=\sum_{j<k}A^{k-1-j}D^j$; distinct equal-count words have distinct intercepts; the pure one-exceptional-block obstruction applies.
-- source:
--   Collatz frozen-gap project (private); rotation/interchange method after K. Knight, Discrete Math. 349 (2026), 114812, and rStation paper 4 v1 (Mahler), Lemma 2 and Corollary 1.

import Mathlib
import Definitions.hex_c9.hex_13.Def_FrozenGapBalancedWords

namespace FrozenGapSingleBlockCollatz
open BalancedFrozenGap
theorem single_block_no_fixed_point (X Y : List Bool) (hF : X.count false = Y.count false)
    (hT : X.count true = Y.count true) (hne : X ≠ Y) (k : ℕ) (hk : 3 ≤ k) :
    ¬ ∃ z : ℤ, wordMap ((List.replicate (k - 1) X).flatten ++ Y) (z : ℚ) = z := by sorry
end FrozenGapSingleBlockCollatz
