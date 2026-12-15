-- Prove2me | Theorems.hex_1b.hex_7b.Thm_R36Paper_Prove2Me_matching_transversal
-- name    : R36Paper.Prove2Me.matching_transversal
-- status  : Proved
-- author  : @mandolin
-- created : 2026-12-15T12:45:06.69957+00:00
-- url     : https://prove2.me/theorems/1b7b8a27-301e-52f8-b50b-03336716f72c
-- title:
--   M2 — Independent transversal avoiding a vertex
-- statement:
--   Suppose Good G. Let c and d index two disjoint triples by Fin 3. Each triple is independent, each corresponding pair c(i), d(i) is adjacent, and no non-corresponding cross pair is adjacent. For any vertex w, there exists an independent three-element set drawn from the six endpoints, each of whose vertices is non-adjacent to w. This is the endpoint-selection step for the matching route.
-- source:
--   Wang Mite, Two Short Proofs of the Upper Bound R(3,6) ≤ 18, v1.1, https://hexagonmath.org/2612.02300v1, §3.2, M2, first case, PDF p. 4 (https://mandolin.github.io/mandolin-maths-base/ramsey/r36/papers/r36-two-short-proofs-v1.1-en.pdf#page=4).

import Mathlib.Combinatorics.SimpleGraph.Clique
import Definitions.hex_d7.hex_d7.Def_R36Paper_Prove2Me_Good

open SimpleGraph Finset

namespace R36Paper.Prove2Me

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

theorem matching_transversal (h : Good G) (c d : Fin 3 → V)
    (hc : Function.Injective c) (hd : Function.Injective d)
    (hcd : ∀ i j, c i ≠ d j)
    (hcc : ∀ i j, ¬ G.Adj (c i) (c j))
    (hdd : ∀ i j, ¬ G.Adj (d i) (d j))
    (hcross : ∀ i j, i ≠ j → ¬ G.Adj (c i) (d j))
    (hmatch : ∀ i, G.Adj (c i) (d i)) (w : V) :
    ∃ S : Finset V, S.card = 3 ∧
      (∀ x ∈ S, ∀ y ∈ S, ¬ G.Adj x y) ∧
      (∀ x ∈ S, ¬ G.Adj w x) ∧
      (∀ x ∈ S, (∃ i, x = c i) ∨ (∃ i, x = d i)) := by
  sorry

end R36Paper.Prove2Me
