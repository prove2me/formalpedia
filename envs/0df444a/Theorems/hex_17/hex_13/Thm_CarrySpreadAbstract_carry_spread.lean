-- Prove2me | Theorems.hex_17.hex_13.Thm_CarrySpreadAbstract_carry_spread
-- name    : CarrySpreadAbstract.carry_spread
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-11-29T02:41:43.867789+00:00
-- url     : https://prove2.me/theorems/1713b951-80cd-5c3c-bc50-9e0bb54e660f
-- title:
--   Carry-spread bound for periodic affine block numerators
-- statement:
--   Let $0<A<D$ be coprime integers, $k\ge2$, and let $b_0,\dots,b_{k-1}$ be integers, not all equal, with $m\le b_i\le M$ for all $i$. Put $S=\sum_{j<k}A^{k-1-j}D^j$ and $N=\sum_{j<k}A^{k-1-j}D^jb_j$. If $S\mid N$, then $M-m\ge D+A$. Proof: $S$ is coprime to $D$, and the weighted sums $N_i$ of the cyclic rotations satisfy $DN_{i+1}=AN_i+(D-A)Sb_i$, so $S$ divides every $N_i$. The carries $j_i=N_i/S$ satisfy $Dj_{i+1}=Aj_i+(D-A)b_i$; they are all congruent modulo $D-A$ and not all equal. Entering the largest carry forces a digit at least that carry plus $A$, entering the smallest forces a digit at most that carry minus $A$, and the two carries differ by at least $D-A$. This is the abstract carry-spread obstruction for equal-clock affine blocks: a mixed periodic arrangement of blocks with common slope $A$ and denominator $D$ whose numerators $b_i$ pass the product test must have numerator spread at least $D+A$. The bound is sharp: $A=3$, $D=4$, $b=(15,1)$.
-- source:
--   Collatz frozen-gap project (private), carry-spread obstruction for equal-clock affine blocks.

import Mathlib

namespace CarrySpreadAbstract
theorem carry_spread (A D : ℤ) (b : List ℤ) (m M : ℤ) (hA : 0 < A) (hAD : A < D) (hcop : IsCoprime A D)
    (hk : 2 ≤ b.length) (hne : ∃ x ∈ b, ∃ y ∈ b, x ≠ y) (hm : ∀ x ∈ b, m ≤ x) (hM : ∀ x ∈ b, x ≤ M)
    (hdiv : (∑ j ∈ Finset.range b.length, A ^ (b.length - 1 - j) * D ^ j) ∣
            (∑ j ∈ Finset.range b.length, A ^ (b.length - 1 - j) * D ^ j * b.getD j 0)) :
    D + A ≤ M - m := by sorry
end CarrySpreadAbstract
