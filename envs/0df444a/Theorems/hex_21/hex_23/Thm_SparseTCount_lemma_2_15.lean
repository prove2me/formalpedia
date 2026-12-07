-- Prove2me | Theorems.hex_21.hex_23.Thm_SparseTCount_lemma_2_15
-- name    : SparseTCount.lemma_2_15
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-07T09:28:54.485621+00:00
-- url     : https://prove2.me/theorems/2123e491-f9f8-57e2-89ad-404950ef23e6
-- title:
--   Lemma 2.15 — well-separated families of row/column-sparse matrix supports
-- statement:
--   There are constants $\gamma>0$, $c>0$ and $n_0$ such that for all $n\ge n_0$, with $N=2^n$, and every integer $4\le s\le N$ there are an integer $r$ with $s/4\le r\le s$ and a family $\mathcal P$ of subsets of $[N]\times[N]$ such that
--
--   1. every $P\in\mathcal P$ contains exactly $r$ positions in each row and at most $s$ positions in each column;
--   2. $|P\,\triangle\,P'|\ge\gamma Ns$ for all distinct $P,P'\in\mathcal P$;
--   3. $\log_2|\mathcal P|\ \ge\ c\,Ns\log_2(2N/s)$.
--
--   These families give the hard matrices of the block-encoding lower bound (Theorem 5.6).
--
--   Differences from the source:
--   - reading: 'every P ∈ 𝒫 contains r positions in each row … where s/4 ≤ r ≤ s' → one r, chosen before the family, common to all P ∈ 𝒫; reason: the sentence names a single r and both constructions of the proof fix r (⌊s/2⌋, or the largest power of two ≤ s/2)
--   - reading: log |𝒫| = Ω(Ns log(2N/s)); 'for all sufficiently large n' → ∃ c > 0 and n₀, quantified before n and s, with c·N·s·log₂(2N/s) ≤ log₂|𝒫|; reason: the base of log only rescales the Ω constant; 'sufficiently large' is an explicit threshold n₀
--   - encoding: subsets of [N] × [N], rows and columns → Finset (Fin 2^n × Fin 2^n); row i = positions with first coordinate i; reason: notation only
-- source:
--   Li, Ou, Wang, Yao, Yuan, Zhang, Optimal T Counts under Sparsity: from QROM to State Preparation and Block Encoding, arXiv:2607.28260v2, Lemma 2.15, p. 15

import Mathlib

namespace SparseTCount

/-- Lemma 2.15 (arXiv:2607.28260v2, p. 15). There are constants `γ > 0`, `c > 0` and `n₀` such that
for all `n ≥ n₀`, with `N = 2^n`, and every integer `4 ≤ s ≤ N`, there are an integer `r` with
`s/4 ≤ r ≤ s` and a family `𝒫` of subsets of `[N] × [N]` such that every `P ∈ Pfam` has exactly `r`
positions in each row and at most `s` positions in each column, `|P △ P'| ≥ γ N s` for all distinct
`P, P' ∈ Pfam`, and `log₂ |Pfam| ≥ c N s log₂(2N/s)`. -/
theorem lemma_2_15 :
    ∃ γ : ℝ, 0 < γ ∧ ∃ c : ℝ, 0 < c ∧ ∃ n₀ : ℕ,
      ∀ n : ℕ, n₀ ≤ n → ∀ s : ℕ, 4 ≤ s → s ≤ 2 ^ n →
        ∃ r : ℕ, (s : ℝ) / 4 ≤ r ∧ r ≤ s ∧
          ∃ Pfam : Finset (Finset (Fin (2 ^ n) × Fin (2 ^ n))),
            (∀ P ∈ Pfam, ∀ i : Fin (2 ^ n), (P.filter fun p => p.1 = i).card = r) ∧
            (∀ P ∈ Pfam, ∀ j : Fin (2 ^ n), (P.filter fun p => p.2 = j).card ≤ s) ∧
            (∀ P ∈ Pfam, ∀ P' ∈ Pfam, P ≠ P' → γ * (2 ^ n : ℝ) * s ≤ (symmDiff P P').card) ∧
            c * (2 ^ n : ℝ) * s * Real.logb 2 (2 * (2 ^ n : ℝ) / s) ≤ Real.logb 2 Pfam.card := by sorry

end SparseTCount
