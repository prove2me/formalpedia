-- Prove2me | Theorems.hex_41.hex_ea.Thm_FrozenGapPrimePowerCollatz_aligned_blocks_period
-- name    : FrozenGapPrimePowerCollatz.aligned_blocks_period
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-11-29T03:24:22.208762+00:00
-- url     : https://prove2.me/theorems/41eafa3f-3646-529e-9373-e852eb00b411
-- title:
--   Aligned two-block words with a small cyclotomic gcd can close only along a periodic mask
-- statement:
--   Let $F_1(x)=(2187x+189)/2048$ and $F_2(x)=(59049x+5103)/65536$. Let $X,Y$ be words over $\{1,2\}$ with the same letter counts $(U,V)$, so both composites have slope $A=3^{7U+10V}$ and denominator $D=2^{11U+16V}$, with $A<D$; let $B_X,B_Y$ be their integer intercepts and $c=B_Y-B_X$. Let $q\ge2$, $m\ge1$, put $\Phi=\sum_{j<q}A^{(q-1-j)m}D^{jm}$, and assume $\gcd(\Phi,c)<D-A$. If the word obtained by placing $Y$ at the positions $i<qm$ with $v_i=1$ and $X$ elsewhere has an integer fixed point, then the mask $v$ has period $m$. Proof: the concatenation has slope $A^{qm}$, denominator $D^{qm}$ and intercept $B_XS+cT$ where $S=\sum_iA^{qm-1-i}D^i$ and $T$ is the mask-weighted sum; closure gives $S\mid cT$; $\Phi\mid S$; then the block-periodicity theorem for homogenized cyclotomic divisibility applies. For $q$ prime and $m=q^{r-1}$ this excludes primitive aligned macro words of prime-power length whenever the gcd condition holds.
-- source:
--   Collatz frozen-gap project (private); rotation/interchange method after K. Knight, Discrete Math. 349 (2026), 114812, and rStation paper 4 v1 (Mahler), Lemma 2 and Corollary 1.

import Mathlib
import Definitions.hex_c9.hex_13.Def_FrozenGapBalancedWords

namespace FrozenGapPrimePowerCollatz
open BalancedFrozenGap
theorem aligned_blocks_period (X Y : List Bool)
    (hF : X.count false = Y.count false) (hT : X.count true = Y.count true)
    (hstrict : 3 ^ (7 * X.count false + 10 * X.count true) <
      2 ^ (11 * X.count false + 16 * X.count true))
    (q m : ℕ) (hq : 2 ≤ q) (hm : 0 < m) (v : ℕ → Bool)
    (hsmall : (Int.gcd (∑ j ∈ Finset.range q,
        ((3 : ℤ) ^ (7 * X.count false + 10 * X.count true)) ^ ((q - 1 - j) * m) *
          ((2 : ℤ) ^ (11 * X.count false + 16 * X.count true)) ^ (j * m))
        ((((2 : ℚ) ^ (11 * Y.count false + 16 * Y.count true)) * wordMap Y 0).num -
          (((2 : ℚ) ^ (11 * X.count false + 16 * X.count true)) * wordMap X 0).num) : ℤ) <
      (2 : ℤ) ^ (11 * X.count false + 16 * X.count true) -
        (3 : ℤ) ^ (7 * X.count false + 10 * X.count true))
    (hfix : ∃ z : ℤ, wordMap (List.ofFn (fun i : Fin (q * m) => if v i.val then Y else X)).flatten
      (z : ℚ) = z) :
    ∀ i, i + m < q * m → v i = v (i + m) := by sorry
end FrozenGapPrimePowerCollatz
