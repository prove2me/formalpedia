-- Prove2me | Theorems.hex_39.hex_60.Thm_AHU_UnionFind_lemma_4_1
-- name    : AHU.UnionFind.lemma_4_1
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T12:54:52.515897+00:00
-- url     : https://prove2.me/theorems/39601bbb-9c46-5710-9785-277d766335d3
-- title:
--   Lemma 4.1 — under union by size, a tree of height ≥ h has at least $2^h$ vertices
-- statement:
--   Let $n\ge0$ and let $\sigma$ be a sequence of UNION and FIND instructions on $n$ elements executed by union by size — the root of the tree with fewer vertices becomes a son of the root of the larger, ties broken arbitrarily — either without path compression or with it (Algorithm 4.3). Then in the resulting forest every tree with root $r$ and every $h$ with $h\le\mathrm{height}(r)$ satisfy
--   $$2^h\le|\text{vertices of the tree of }r|,$$
--   i.e. no tree has height $\ge h$ unless it has at least $2^h$ vertices.
--
--   Differences from the source:
--   - generalization: the forest built by union by size with FINDs that do not compress (the setting of p. 130) → every run with or without path compression (flag pc), the case pc = true being Algorithm 4.3; reason: pc = false is the book's setting; with compression the vertex sets of the trees are the same and heights can only decrease
--   - encoding: ties broken arbitrarily → every tie-breaking function tie : ℕ → Bool, the m-th UNION of the run using tie m at a tie; reason: on a fixed σ any tie-breaking behaviour is a sequence of choices, one per UNION
--   - encoding: UNION(i, j, k) replaces the two disjoint sets named i and j by their union named k; no two sets are ever given the same name (p. 124) → a run exists exactly when every UNION names two current sets with distinct roots and a name k used by no third set; reason: the book's standing assumption on the instruction sequence; FIND is always executable
--   - encoding: elements and set names 1, …, n → Fin n (i ↦ i − 1); vertex v_i of the forest is element i; reason: 0-based indices; ELEMENT[i] = v_i is the identity because there are no INSERTs
-- source:
--   Aho, Hopcroft & Ullman, The Design and Analysis of Computer Algorithms (1974), Lemma 4.1, p. 130

import Mathlib
import Definitions.hex_93.hex_e7.Def_AHU_UnionFind_Forest
import Definitions.hex_95.hex_e3.Def_AHU_UnionFind_Algorithm43

namespace AHU.UnionFind

/-- **Lemma 4.1 (AHU 1974, p. 130).** If in executing each UNION instruction the root of the
tree with fewer vertices (ties broken arbitrarily) is made a son of the root of the larger, then
no tree in the forest has height `≥ h` unless it has at least `2^h` vertices.

Stated for every run of union by size on `n` elements, with any tie-breaking `tie`, both without
path compression (`pc = false`, the setting of the lemma) and with it (`pc = true`,
Algorithm 4.3): every tree of the final forest, with root `r`, of height `≥ h` has `≥ 2^h`
vertices. -/
theorem lemma_4_1 {n : ℕ} (pc : Bool) (tie : ℕ → Bool) (σ : List (Instr n)) (cost : ℕ)
    (s : State n) (hrun : RunWith pc tie 0 (init n) σ cost s)
    (r : Fin n) (hr : s.father r = none) (h : ℕ) (hh : h ≤ height s.father r) :
    2 ^ h ≤ (treeVerts s.father r).card := by sorry

end AHU.UnionFind
