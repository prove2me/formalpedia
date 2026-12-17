-- Prove2me | Theorems.hex_2f.hex_95.Thm_DownstreamSwap_lemma_2
-- name    : DownstreamSwap.lemma_2
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-16T21:28:50.418494+00:00
-- url     : https://prove2.me/theorems/2f95041a-8134-5ee1-b301-01972d15cdfc
-- title:
--   Lemma 2 — $n$-fold halfspace intersections cut out $m^{O(nd)}$ subsets of an $m$-point set (corrected: $m\ge2$ when $n\ge1$)
-- statement:
--   There is a universal constant $c>0$ such that for every $d,n$ and every finite $P\subset\mathbb R^d$ with $m=|P|$, if $m\ge2$ or $n=0$ then
--   $$|P(n)|\le m^{c\,n\,d},\qquad P(n)=\{P\cap H_1\cap\dots\cap H_n: H_j\text{ halfspaces of }\mathbb R^d\}.$$
--
--   Differences from the source:
--   - encoding: |P(n)| = m^{O(nd)} → |P(n)| ≤ m^{c·n·d} with one universal c > 0 chosen before d, n and P; reason: the O(·) in the exponent is a universal constant (the proof gives |P(n)| ≤ O(m^{d+1})^n)
--   - correction: any finite P with |P| = m → m ≥ 2 or n = 0; reason: for m = 1 and n ≥ 1, P(n) = {∅, P} has 2 elements while 1^{cnd} = 1; for m = 0 and n ≥ 1, |P(n)| = 1 > 0 = 0^{cnd}; see DISPROOF.md. For n = 0, |P(0)| = 1 = m^0 for every m, so that case is kept
--   - encoding: halfspaces in R^d → closed halfspaces {x | ⟨a, x⟩ ≤ b} with a ≠ 0; reason: on a finite set open and closed halfspaces cut out the same subsets
-- source:
--   Rivkin et al., Improved Multi-Dimensional Forecasting for Swap Regret, arXiv:2606.29533v1, Lemma 2, p. 10

import Mathlib
import Definitions.hex_51.hex_6e.Def_DownstreamSwap_Model
import Definitions.hex_d5.hex_16.Def_DownstreamSwap_Partitions

namespace DownstreamSwap

/-- **Lemma 2** (Rivkin et al., Improved Multi-Dimensional Forecasting for Swap Regret,
arXiv:2606.29533v1, Lemma 2, p. 10). Let `P ⊂ ℝ^d` be a finite set with `|P| = m` and
`P(n) = {P ∩ ⋂_{j=1}^n H_j | H_1, …, H_n halfspaces in ℝ^d}`. Then `|P(n)| = m^{O(nd)}`.

**Formalization Note.**
* `m^{O(nd)}` is `m^{c·n·d}` for one universal constant `c > 0`, chosen before `d`, `n` and `P`.
* `P(n)` is `halfspaceTraces P n` (closed halfspaces; on a finite set the same family as open
  ones).
* Boundary correction: the cases `m ≤ 1` with `n ≥ 1` are excluded (hypothesis
  `2 ≤ m ∨ n = 0`). For `m = 1`, `P(1) = {∅, P}` has two elements while `1^{c n d} = 1`; for
  `m = 0`, `|P(1)| = 1 > 0 = 0^{c d}` (see `DISPROOF.md`). For `n = 0` the claim holds for every
  `m` (`|P(0)| = 1 = m^0`) and is kept.
-/
theorem lemma_2 :
    ∃ c : ℝ, 0 < c ∧ ∀ (d n : ℕ) (P : Finset (Fin d → ℝ)), (2 ≤ P.card ∨ n = 0) →
      ((halfspaceTraces P n).card : ℝ) ≤ (P.card : ℝ) ^ (c * n * d) := by sorry

end DownstreamSwap
