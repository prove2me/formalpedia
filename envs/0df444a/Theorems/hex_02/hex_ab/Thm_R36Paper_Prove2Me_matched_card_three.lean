-- Prove2me | Theorems.hex_02.hex_ab.Thm_R36Paper_Prove2Me_matched_card_three
-- name    : R36Paper.Prove2Me.matched_card_three
-- status  : Proved
-- author  : @mandolin
-- created : 2026-12-15T12:44:57.731383+00:00
-- url     : https://prove2.me/theorems/02ab9757-aa7b-56c4-9207-85dfd0e32b83
-- title:
--   M1 — Exactly three matched vertices
-- statement:
--   Suppose G is a finite triangle-free graph with no independent six-set. Let C and D be disjoint independent four-sets, and suppose some z in D is non-adjacent to every member of C. Then exactly three vertices of D have a red neighbour in C. In the rooted matching configuration this is the number of matching edges.
-- source:
--   Wang Mite, Two Short Proofs of the Upper Bound R(3,6) ≤ 18, v1.1, https://hexagonmath.org/2612.02300v1, §3.1, M1, PDF p. 3 (https://mandolin.github.io/mandolin-maths-base/ramsey/r36/papers/r36-two-short-proofs-v1.1-en.pdf#page=3).

import Mathlib.Combinatorics.SimpleGraph.Clique
import Definitions.hex_d7.hex_d7.Def_R36Paper_Prove2Me_Good

open SimpleGraph Finset

namespace R36Paper.Prove2Me

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

theorem matched_card_three (h : Good G) (C D : Finset V)
    (hC : C.card = 4) (hD : D.card = 4) (hCD : Disjoint C D)
    (hiC : ∀ a ∈ C, ∀ b ∈ C, ¬ G.Adj a b)
    (hiD : ∀ a ∈ D, ∀ b ∈ D, ¬ G.Adj a b)
    (z : V) (hz : z ∈ D) (hzC : ∀ c ∈ C, ¬ G.Adj c z) :
    (D.filter (fun d => ¬ (∀ c ∈ C, ¬ G.Adj c d))).card = 3 := by
  sorry

end R36Paper.Prove2Me
