-- Prove2me | Theorems.hex_20.hex_a7.Thm_DuelingMultiPieces_lemma_3
-- name    : DuelingMultiPieces.lemma_3
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-16T19:29:46.879922+00:00
-- url     : https://prove2.me/theorems/20a7c7a0-36de-5066-a30a-981905fde3b9
-- title:
--   Lemma 3 — a bit vector far from exponentially many given vectors
-- statement:
--   There is a constant $n_0>0$ such that for every sequence $a^1,a^2,\dots$ of infinite bit vectors there is an infinite bit vector $s$ with the following property: for every $n\ge n_0$ that is a power of $2$ and every $i\in[2\cdot2^{2n}]$, the Hamming distance between the first $10n$ bits of $s$ and the first $10n$ bits of $a^i$ is at least $n/2$.
--
--   Differences from the source:
--   - encoding: bit vectors in {0,1}^{ℕ*} and sequences indexed from 1; i ∈ [2·2^{2n}] → ℕ → Bool indexed from 0; a i is a^{i+1}; i < 2·2^{2n}; first 10n bits are indices 0,…,10n−1; reason: Lean convention; same instances
-- source:
--   Brânzei and Phillips, Dueling over Multiple Pieces of Dessert, arXiv:2602.11486v1, Lemma 3, p. 30

import Mathlib

namespace DuelingMultiPieces

open MeasureTheory Set

/-- **Lemma 3** (Brânzei and Phillips, Dueling over Multiple Pieces of Dessert, arXiv:2602.11486v1, Lemma 3, p. 30). There is a constant `n₀ > 0` such that for every sequence
`a = a¹, a², …` of infinite bit vectors there is an infinite bit vector `s = s(a)` such that for
every `n ≥ n₀` that is a power of `2` and all `i ∈ [2 · 2^{2n}]`, the Hamming distance between the
first `10n` bits of `s` and the first `10n` bits of `aⁱ` is at least `n/2`.

**Formalization Note.** Bit vectors are `ℕ → Bool` indexed from `0` (the paper's `ℕ*` from `1`);
`a i` is the paper's `a^{i+1}`, so `i ∈ [2·2^{2n}]` becomes `i < 2 * 2 ^ (2 * n)`. The first `10n`
bits are the indices `0, …, 10n − 1`. `n₀` is chosen before `a` ("independent of a"). The range
`[2·2^{2n}]` is the statement's; eq. (58) writes `[2·2^n]`, a typo (see the item's differences). -/
theorem lemma_3 :
    ∃ n₀ : ℕ, 0 < n₀ ∧ ∀ a : ℕ → ℕ → Bool, ∃ s : ℕ → Bool,
      ∀ n : ℕ, n₀ ≤ n → (∃ m : ℕ, n = 2 ^ m) → ∀ i : ℕ, i < 2 * 2 ^ (2 * n) →
        (n : ℝ) / 2 ≤ (((Finset.range (10 * n)).filter (fun j => s j ≠ a i j)).card : ℝ) := by sorry

end DuelingMultiPieces
