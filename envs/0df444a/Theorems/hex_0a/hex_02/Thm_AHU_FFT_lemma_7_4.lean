-- Prove2me | Theorems.hex_0a.hex_02.Thm_AHU_FFT_lemma_7_4
-- name    : AHU.FFT.lemma_7_4
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T12:51:50.401883+00:00
-- url     : https://prove2.me/theorems/0a02a191-be74-5947-9906-d4b9aa159b99
-- title:
--   Lemma 7.4: Σ_{i<2^k} a^i = Π_{i<k} (1 + a^{2^i})
-- statement:
--   Let $R=(S,+,\cdot,0,1)$ be a commutative ring and $n=2^k$, $k\ge1$. For all $a\in S$, $\sum_{i=0}^{n-1}a^i=\prod_{i=0}^{k-1}(1+a^{2^i})$.
--
--   Differences from the source: none.
-- source:
--   Aho, Hopcroft & Ullman, The Design and Analysis of Computer Algorithms (1974), Lemma 7.4, p. 265

import Mathlib

namespace AHU.FFT

/-- **Lemma 7.4** (Aho–Hopcroft–Ullman 1974, p. 265). Let `R = (S, +, ·, 0, 1)` be a commutative
ring and `n = 2^k`, `k ≥ 1` (standing assumption of §7.3). For all `a ∈ S`,
`∑_{i=0}^{n-1} a^i = ∏_{i=0}^{k-1} (1 + a^{2^i})`. -/
theorem lemma_7_4 {S : Type*} [CommRing S] (k : ℕ) (hk : 1 ≤ k) (a : S) :
    ∑ i ∈ Finset.range (2 ^ k), a ^ i = ∏ i ∈ Finset.range k, (1 + a ^ (2 ^ i)) := by sorry

end AHU.FFT
