-- Prove2me | Theorems.hex_08.hex_b7.Thm_SparseTCount_lemma_2_14
-- name    : SparseTCount.lemma_2_14
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-07T09:28:54.154518+00:00
-- url     : https://prove2.me/theorems/08b762a4-f797-5195-8a37-2b60a6b42b20
-- title:
--   Lemma 2.14 — many $s$-subsets of $[N]$ with pairwise intersections $\le s/2$
-- statement:
--   There are absolute constants $K>2$ and $c>0$ such that for all integers $N$ and $s$ with $1\le s\le N/K$ there is a family $\mathcal F$ of $s$-element subsets of $[N]=\{0,\dots,N-1\}$ with
--   $$|S\cap S'|\le\frac s2\quad(S\neq S'\in\mathcal F)\qquad\text{and}\qquad\log_2|\mathcal F|\ \ge\ c\,s\log_2\frac Ns .$$
--
--   These families give the hard supports of the state-preparation lower bound (Theorem 5.5).
--
--   Differences from the source:
--   - reading: log₂|F| = Ω(s log(N/s)) → ∃ c > 0 absolute, quantified with K before N and s, with c·s·log₂(N/s) ≤ log₂|F|; reason: the paper's Ω is an absolute constant; the inner log is base 2 as everywhere in the paper
--   - encoding: [N] = {0, …, N−1} → Fin N; reason: notation only
-- source:
--   Li, Ou, Wang, Yao, Yuan, Zhang, Optimal T Counts under Sparsity: from QROM to State Preparation and Block Encoding, arXiv:2607.28260v2, Lemma 2.14, p. 14

import Mathlib

namespace SparseTCount

/-- Lemma 2.14 (arXiv:2607.28260v2, p. 14). There is an absolute constant `K > 2` (and an
absolute constant `c > 0` in the `Ω`) such that for integers `1 ≤ s ≤ N/K` there is a family `ℱ`
of `s`-element subsets of `[N]` with `|S ∩ S'| ≤ s/2` for all distinct `S, S' ∈ ℱ` and
`log₂ |ℱ| ≥ c s log₂(N/s)`. -/
theorem lemma_2_14 :
    ∃ K : ℝ, 2 < K ∧ ∃ c : ℝ, 0 < c ∧
      ∀ N s : ℕ, 1 ≤ s → (s : ℝ) ≤ N / K →
        ∃ ℱ : Finset (Finset (Fin N)),
          (∀ S ∈ ℱ, S.card = s) ∧
          (∀ S ∈ ℱ, ∀ S' ∈ ℱ, S ≠ S' → ((S ∩ S').card : ℝ) ≤ s / 2) ∧
          c * s * Real.logb 2 ((N : ℝ) / s) ≤ Real.logb 2 ℱ.card := by sorry

end SparseTCount
