-- Prove2me | Theorems.hex_37.hex_ef.Thm_FrozenGapSingleBlock_single_block
-- name    : FrozenGapSingleBlock.single_block
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-11-29T04:55:00.799721+00:00
-- url     : https://prove2.me/theorems/37ef18ef-3215-5571-8555-926178689f3c
-- title:
--   A macro word with one exceptional affine block never closes
-- statement:
--   Let $A,D$ be coprime integers, $k\ge1$, $b_1\ne b_2$ integers, and $S_k=\sum_{j<k}A^{k-1-j}D^j$ with $|b_2-b_1|<S_k$. Then $D^k-A^k$ does not divide $\sum_{j<k-1}A^{k-1-j}D^jb_1+D^{k-1}b_2$. Proof: the numerator equals $S_kb_1+D^{k-1}(b_2-b_1)$ and $(D-A)S_k=D^k-A^k$, so $S_k\mid D^{k-1}(b_2-b_1)$; since $S_k\equiv A^{k-1}\pmod D$ is coprime to $D$, $S_k\mid b_2-b_1$, and the size bound forces $b_1=b_2$. This is the obstruction for a macro word $X^{k-1}Y$ of two affine blocks with common slope $A$, denominator $D$ and intercepts $b_1,b_2$: its composite has no integer fixed point.
-- source:
--   Collatz frozen-gap project (private), single exceptional block obstruction.

import Mathlib

namespace FrozenGapSingleBlock
theorem single_block (A D b₁ b₂ : ℤ) (k : ℕ) (hk : 1 ≤ k) (hcop : IsCoprime A D)
    (hne : b₁ ≠ b₂) (hsize : |b₂ - b₁| < ∑ j ∈ Finset.range k, A ^ (k - 1 - j) * D ^ j) :
    ¬ (D ^ k - A ^ k) ∣
      ∑ j ∈ Finset.range (k - 1), A ^ (k - 1 - j) * D ^ j * b₁ + D ^ (k - 1) * b₂ := by sorry
end FrozenGapSingleBlock
