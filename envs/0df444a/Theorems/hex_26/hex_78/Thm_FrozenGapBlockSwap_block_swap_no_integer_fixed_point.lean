-- Prove2me | Theorems.hex_26.hex_78.Thm_FrozenGapBlockSwap_block_swap_no_integer_fixed_point
-- name    : FrozenGapBlockSwap.block_swap_no_integer_fixed_point
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-11-29T00:33:11.967209+00:00
-- url     : https://prove2.me/theorems/26789d73-8d47-5f7d-9333-c6b300ede85f
-- title:
--   Balanced arrangements of two one-swap blocks have no integral fixed point
-- statement:
--   Let $F_1(x)=(2187x+189)/2048$ and $F_2(x)=(59049x+5103)/65536$. Let $P,S$ be arbitrary words over $\{1,2\}$ and put $X=P\,12\,S$ and $Y=P\,21\,S$, two blocks with the same letter counts differing by one adjacent interchange. For $0<a<n$ and any intercept $r$, form the word obtained from the mechanical (cyclically balanced) word of length $n$, slope $a/n$ and intercept $r$ by replacing each letter 2 with $Y$ and each letter 1 with $X$. Then the composite of the $F_i$ along this word has no integer fixed point. The family of such words has exponential growth (entropy $1/2$ bit per letter), so this excludes a positive-entropy class of frozen-gap cycle words at every length. Proof idea: rotating the block arrangement by one block is a rotation of the word and preserves integral closure; two phases differ by one swap $XY\leftrightarrow YX$, which changes the intercept by $35\cdot2^a3^b(D_0-A_0)$, while the full defect is $(D_0-A_0)G$ with $G\ge D_0>35$.
-- source:
--   Collatz frozen-gap project (private), block-mechanical theorem; rotation/interchange method after K. Knight, Collatz high cycles do not exist, Discrete Math. 349 (2026), 114812, and rStation paper 4 v1 (Mahler).

import Mathlib
import Definitions.hex_c9.hex_13.Def_FrozenGapBalancedWords

namespace FrozenGapBlockSwap
open BalancedFrozenGap
theorem block_swap_no_integer_fixed_point (P S : List Bool) (n a r : ℕ) (ha0 : 0 < a)
    (han : a < n) :
    ¬ ∃ x : ℤ, wordMap ((mech a n r).flatMap
      (fun b => if b then P ++ [true, false] ++ S else P ++ [false, true] ++ S)) (x : ℚ) = x := by sorry
end FrozenGapBlockSwap
