-- Prove2me | Theorems.hex_37.hex_c3.Thm_ExpAssortNest_lemma_13
-- name    : ExpAssortNest.lemma_13
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-16T22:03:10.126655+00:00
-- url     : https://prove2.me/theorems/37c3ea5d-56e5-53e0-a380-b31618bc3e7e
-- title:
--   Lemma 13 — two proper design assortments separating two non-singleton nests
-- statement:
--   Fix two distinct nests $N,N'$ of a partition of $[n]$ with $|N|,|N'|\ge2$, and the Section 3 design. There are $S,S'\in S$ with $S\subsetneq[n]$, $S'\subsetneq[n]$ such that $N\cap S$, $N\cap S'$, $N'\cap S$, $N'\cap S'$ are nonempty; $N\cap S\subsetneq N$ or $N\cap S'\subsetneq N$, and $N'\cap S\subsetneq N'$ or $N'\cap S'\subsetneq N'$; $(N\cap S,N'\cap S)\neq(N\cap S',N'\cap S')$; and $(N\cap S',N'\cap S')\neq(N,N')$.
--
--   Differences from the source:
--   - encoding: items [n] = {1,…,n}, outside option 0, digit positions ℓ = 1..L, digits 0..b−1, adjacency entries in {0, 1, null} → Fin n, none : Option (Fin n), Fin L, Fin b, Option Bool (none = null); reason: Lean convention; same instances
-- source:
--   Yu, Ma and Zhao, Experimental Assortments for Choice Estimation and Nest Identification, arXiv:2602.16137v2, Lemma 13, p. 38

import Mathlib
import Definitions.hex_64.hex_b3.Def_ExpAssortNest_Design

namespace ExpAssortNest

/-- **Lemma 13** (Yu, Ma and Zhao, Experimental Assortments for Choice Estimation and Nest
Identification, arXiv:2602.16137v2, Lemma 13, p. 38). Fix two distinct nests `N, N'` with
`|N| ≥ 2` and `|N'| ≥ 2`. Under the encoding-based design of Section 3 there are two proper
experimental assortments `S, S' ∈ S` (`S ⊊ [n]`, `S' ⊊ [n]`) such that both meet both nests;
for each nest at least one of them meets it partially; the induced pairs differ,
`(N ∩ S, N' ∩ S) ≠ (N ∩ S', N' ∩ S')`; and `(N ∩ S', N' ∩ S') ≠ (N, N')`.

**Formalization Note.** The nests are two distinct parts of a partition `P` of `Fin n`
(`Finpartition` of `Finset.univ`); the design is `design σ` with `IsEncoding σ`. -/
theorem lemma_13 {n L b : ℕ} (σ : Fin n → Fin L → Fin b) (hσ : IsEncoding σ)
    (P : Finpartition (Finset.univ : Finset (Fin n))) (N N' : Finset (Fin n))
    (hN : N ∈ P.parts) (hN' : N' ∈ P.parts) (hne : N ≠ N')
    (h2 : 2 ≤ N.card) (h2' : 2 ≤ N'.card) :
    ∃ S ∈ design σ, ∃ S' ∈ design σ, S ≠ Finset.univ ∧ S' ≠ Finset.univ ∧
      (N ∩ S).Nonempty ∧ (N ∩ S').Nonempty ∧ (N' ∩ S).Nonempty ∧ (N' ∩ S').Nonempty ∧
      (N ∩ S ⊂ N ∨ N ∩ S' ⊂ N) ∧ (N' ∩ S ⊂ N' ∨ N' ∩ S' ⊂ N') ∧
      (N ∩ S, N' ∩ S) ≠ (N ∩ S', N' ∩ S') ∧ (N ∩ S', N' ∩ S') ≠ (N, N') := by sorry

end ExpAssortNest
