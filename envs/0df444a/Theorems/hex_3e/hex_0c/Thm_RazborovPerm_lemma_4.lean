-- Prove2me | Theorems.hex_3e.hex_0c.Thm_RazborovPerm_lemma_4
-- name    : RazborovPerm.lemma_4
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T05:38:55.443106+00:00
-- url     : https://prove2.me/theorems/3e0c2b70-32a0-5816-9506-f53f91beba1a
-- title:
--   Lemma 4 — $r$ disjoint nonempty matchings contain $\ge\sqrt r/s$ whose union is a forest
-- statement:
--   Let $s\ge1$ and let $T$ be a family of $r$ matchings, each with at most $s$ edges, all nonempty and pairwise disjoint. Then there exists $T_0\subseteq T$ with $|T_0|\ge\sqrt r/s$ such that $\bigcup T_0$ is a forest.
--
--   Differences from the source:
--   - generalization: T ⊆ 𝔘 with s = s(m) and card T = r = r(m) from (20)–(21) → every s ≥ 1 and every r; T any r matchings with at most s edges each; reason: the proof uses only that the members are disjoint nonempty matchings of at most s edges; s = s(m), r = r(m) is a special case
--   - encoding: √r/s → hypothesis s ≥ 1; reason: only excludes s = 0, where √r/s is undefined (and no nonempty matching lies in 𝔘)
--   - encoding: forest: a graph without cycles → the simple graph on V ⊕ W with v_i ~ w_j iff e_ij ∈ ⋃T₀ is acyclic; reason: same notion
-- source:
--   Razborov, Math. Notes 37 (1985), Lemma 4, p. 490

import Mathlib
import Definitions.hex_41.hex_94.Def_RazborovPerm_Permanent
import Definitions.hex_7e.hex_9c.Def_RazborovPerm_Random

set_option autoImplicit false

namespace RazborovPerm

/-- Lemma 4 (Razborov, Math. Notes 37 (1985), p. 490), for every `s ≥ 1` and every `r`. Let `T` be
a family of `r` matchings with at most `s` edges each, all nonempty and pairwise disjoint. Then
some `T₀ ⊆ T` has `card T₀ ≥ √r / s` and `⋃ T₀` is a forest. -/
theorem lemma_4 (m r s : ℕ) (hs : 1 ≤ s) (T : Finset (Finset (Fin m × Fin m)))
    (hT_match : ∀ E ∈ T, IsMatching E ∧ E.card ≤ s) (hT_card : T.card = r)
    (hT_ne : ∀ E ∈ T, E.Nonempty) (hT_disj : (T : Set (Finset (Fin m × Fin m))).PairwiseDisjoint id) :
    ∃ T₀ ⊆ T, Real.sqrt r / s ≤ (T₀.card : ℝ) ∧ IsForest (T₀.biUnion id) := by sorry

end RazborovPerm
