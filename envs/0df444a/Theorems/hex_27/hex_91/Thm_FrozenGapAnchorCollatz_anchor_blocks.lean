-- Prove2me | Theorems.hex_27.hex_91.Thm_FrozenGapAnchorCollatz_anchor_blocks
-- name    : FrozenGapAnchorCollatz.anchor_blocks
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-11-29T05:06:13.872109+00:00
-- url     : https://prove2.me/theorems/27917217-4fd7-50aa-b5b0-7aa9b22d6384
-- title:
--   Block-entry sites of an equal-clock strict frozen-gap cycle lie below the largest block fixed point
-- statement:
--   Let $F_1(x)=(2187x+189)/2048$, $F_2(x)=(59049x+5103)/65536$. Let $W_1,\dots,W_k$ be words with common counts $(u,v)$, $A=3^{7u+10v}<D=2^{11u+16v}$, and let $z\in\mathbb Q$ be a fixed point of the composite along $W_1\cdots W_k$. Then every block-entry site $x_j$ (the image of $z$ under the first $j$ blocks) satisfies $x_j(D-A)\le B_W$ for some block $W$ in the list, where $B_W=D\cdot F_W(0)$ is its intercept. In particular, if a cycle has minimum $q$, then $q(D-A)\le\max_W B_W$. Proof: the entry sites form a periodic orbit of the block maps $(Ax+B_W)/D$, which are contractions; apply the anchor lemma.
-- source:
--   Collatz frozen-gap project (private); rotation/interchange method after K. Knight, Discrete Math. 349 (2026), 114812, and rStation paper 4 v1 (Mahler), Lemma 2 and Corollary 1.

import Mathlib
import Definitions.hex_c9.hex_13.Def_FrozenGapBalancedWords

namespace FrozenGapAnchorCollatz
open BalancedFrozenGap
theorem anchor_blocks (u v : ℕ) (hstrict : 3 ^ (7 * u + 10 * v) < 2 ^ (11 * u + 16 * v))
    (bs : List (List Bool)) (hcnt : ∀ W ∈ bs, W.count false = u ∧ W.count true = v)
    (z : ℚ) (hfix : wordMap bs.flatten z = z) :
    ∀ j < bs.length, ∃ W ∈ bs,
      wordMap (bs.take j).flatten z * ((2 : ℚ) ^ (11 * u + 16 * v) - 3 ^ (7 * u + 10 * v)) ≤
        2 ^ (11 * u + 16 * v) * wordMap W 0 := by sorry
end FrozenGapAnchorCollatz
