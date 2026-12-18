-- Prove2me | Theorems.hex_10.hex_b2.Thm_CreativeOwnership_lemma_2
-- name    : CreativeOwnership.lemma_2
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-17T21:51:54.847502+00:00
-- url     : https://prove2.me/theorems/10b22e13-c7c0-5611-b0aa-68103747c441
-- title:
--   Lemma 2 — leave-one-out maxima of a slowly expanding sequence
-- statement:
--   Let $(Z_i)$ be positive random variables (indexed from $0$) such that (1) for every $\varepsilon>0$, almost surely $Z_n \le (1+\varepsilon)\max_{i<n} Z_i$ for all large $n$, and (2) almost surely $\max_{i\le n} Z_i\to\infty$. Then for every $\varepsilon>0$, almost surely, for all large $n$ and every $j<n$, $\max_{i<n} Z_i \le (1+\varepsilon)\max_{i<n,\, i\ne j} Z_i$.
--
--   Differences from the source:
--   - encoding: Z_1, Z_2, …; max_{i≤n} Z_i ≤ (1+ε) max_{i∈{1..n}∖{j}} Z_i → Z 0, Z 1, …; ∀ i < n, ∃ k < n, k ≠ j ∧ Z i ≤ (1+ε) Z k (and Z_n ≤ (1+ε) max_{i<n} Z_i as ∃ i < n, Z n ≤ (1+ε) Z i); reason: re-indexing from 0 and the max written with quantifiers; equivalent because 1 + ε > 0 and the index sets are finite and nonempty for the large n concerned
-- source:
--   arXiv:2602.12270v1, Lemma 2, p. 33 (PDF 33); Liang and Lu, Creative Ownership in the Age of AI, arXiv:2602.12270v1

import Mathlib

open MeasureTheory Filter

namespace CreativeOwnership

/-- Lemma 2 (arXiv:2602.12270v1, p. 33). Indices start at `0` (the paper's `Z_1, Z_2, …` are
`Z 0, Z 1, …`). Let `Z` be positive random variables such that (1) for every `ε > 0`, almost surely
`Z_n ≤ (1 + ε) max_{i < n} Z_i` for all large `n` (written `∃ i < n, Z_n ≤ (1 + ε) Z_i`), and
(2) almost surely `max_{i ≤ n} Z_i → ∞`. Then for every `ε > 0`, almost surely, for all large `n`
and every `j < n`, `max_{i < n} Z_i ≤ (1 + ε) max_{i < n, i ≠ j} Z_i` (written: every `Z_i` with
`i < n` is at most `(1 + ε) Z_k` for some `k < n`, `k ≠ j`). -/
theorem lemma_2 {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (Z : ℕ → Ω → ℝ) (hmeas : ∀ i, Measurable (Z i)) (hpos : ∀ i ω, 0 < Z i ω)
    (h1 : ∀ ε : ℝ, 0 < ε → ∀ᵐ ω ∂P, ∃ N : ℕ, ∀ n ≥ N, ∃ i < n, Z n ω ≤ (1 + ε) * Z i ω)
    (h2 : ∀ᵐ ω ∂P, Tendsto (fun n : ℕ =>
      (Finset.range (n + 1)).sup' Finset.nonempty_range_add_one (fun i => Z i ω)) atTop atTop) :
    ∀ ε : ℝ, 0 < ε → ∀ᵐ ω ∂P, ∃ N : ℕ, ∀ n ≥ N, ∀ j < n, ∀ i < n,
      ∃ k < n, k ≠ j ∧ Z i ω ≤ (1 + ε) * Z k ω := by sorry

end CreativeOwnership
