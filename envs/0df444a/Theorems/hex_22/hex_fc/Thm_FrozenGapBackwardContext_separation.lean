-- Prove2me | Theorems.hex_22.hex_fc.Thm_FrozenGapBackwardContext_separation
-- name    : FrozenGapBackwardContext.separation
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-11-29T03:56:29.317949+00:00
-- url     : https://prove2.me/theorems/22fcb382-34a6-527f-8300-5875ba7cbc0f
-- title:
--   Backward-context separation: a cycle of two affine branches has two points at distance greater than 2^(-18.3) n^(13.3)
-- statement:
--   Let $c_1,c_2$ be integers and $s$ a finite set of integers such that every $x\in s$ has a predecessor $y\in s$ with $2048x=2187y+c_1$ or $65536x=59049y+c_2$, and every $x\in s$ satisfies $2048\mid2187x+c_1$ or $65536\mid59049x+c_2$. If $|s|\ge5$, then there are distinct $x,y\in s$ with $|s|^{133}<2^{183}(x-y)^{10}$, i.e. $|x-y|>2^{-18.3}|s|^{13.3}$. Proof: two elements sharing their next letter differ by a multiple of $2^{11}$, and two sharing a backward word of ternary clock $P$ differ by a multiple of $3^P$; a ternary Kraft count with weights $3^{-7s},3^{-10s}$, $s=10/133$, carried out by induction on $P$ through the predecessor map, shows that if no two distinct elements are congruent modulo $2^{11}3^P$ then $|s|^{133}\le2^{133}3^{10(P+9)}$; choosing $P$ minimal gives the separation. With $c_1=189$, $c_2=5103$ this is the backward-context separation lemma for integer cycles of the strict frozen-gap maps $F_1(x)=(2187x+189)/2048$, $F_2(x)=(59049x+5103)/65536$.
-- source:
--   Collatz frozen-gap project (private), backward-context separation.

import Mathlib

namespace FrozenGapBackwardContext
theorem separation (c₁ c₂ : ℤ) (s : Finset ℤ)
    (hback : ∀ x ∈ s, ∃ y ∈ s, 2048 * x = 2187 * y + c₁ ∨ 65536 * x = 59049 * y + c₂)
    (hfwd : ∀ x ∈ s, 2048 ∣ 2187 * x + c₁ ∨ 65536 ∣ 59049 * x + c₂) (hn : 5 ≤ s.card) :
    ∃ x ∈ s, ∃ y ∈ s, x ≠ y ∧ (s.card : ℤ) ^ 133 < 2 ^ 183 * (x - y) ^ 10 := by sorry
end FrozenGapBackwardContext
