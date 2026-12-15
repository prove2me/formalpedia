-- Prove2me | Theorems.hex_1a.hex_f8.Thm_R36Paper_Prove2Me_matching_finish
-- name    : R36Paper.Prove2Me.matching_finish
-- status  : Proved
-- author  : @mandolin
-- created : 2026-12-15T12:45:17.794918+00:00
-- url     : https://prove2.me/theorems/1af8dae0-74da-5cb3-baee-86a8e2fcd970
-- title:
--   M2 — Two unmatched vertices force a contradiction
-- statement:
--   Suppose Good G and the same three corresponding matching edges between disjoint independent triples c and d. Let a,z,v be vertices and T a four-set, with a,v outside T, a distinct from z and v, z adjacent to v, and a non-adjacent to z, v, and every vertex of T. Suppose a and z are distinct from and non-adjacent to all six matching endpoints, and every w in T is distinct from z and all six endpoints. These hypotheses imply False. This is the local completion involving the two unmatched vertices.
-- source:
--   Wang Mite, Two Short Proofs of the Upper Bound R(3,6) ≤ 18, v1.1, https://hexagonmath.org/2612.02300v1, §3.2, M2, both cases, PDF p. 4 (https://mandolin.github.io/mandolin-maths-base/ramsey/r36/papers/r36-two-short-proofs-v1.1-en.pdf#page=4).

import Mathlib.Combinatorics.SimpleGraph.Clique
import Definitions.hex_d7.hex_d7.Def_R36Paper_Prove2Me_Good

open SimpleGraph Finset

namespace R36Paper.Prove2Me

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

theorem matching_finish (h : Good G) (c d : Fin 3 → V)
    (hc : Function.Injective c) (hd : Function.Injective d)
    (hcd : ∀ i j, c i ≠ d j)
    (hcc : ∀ i j, ¬ G.Adj (c i) (c j))
    (hdd : ∀ i j, ¬ G.Adj (d i) (d j))
    (hcross : ∀ i j, i ≠ j → ¬ G.Adj (c i) (d j))
    (hmatch : ∀ i, G.Adj (c i) (d i))
    (a z v : V) (T : Finset V) (hT : T.card = 4)
    (ha : a ∉ T) (hv : v ∉ T) (haz : a ≠ z) (hav : a ≠ v)
    (hvz : G.Adj z v) (hazB : ¬ G.Adj a z) (havB : ¬ G.Adj a v)
    (haT : ∀ w ∈ T, ¬ G.Adj a w)
    (haC : ∀ i, a ≠ c i ∧ a ≠ d i ∧ ¬ G.Adj a (c i) ∧ ¬ G.Adj a (d i))
    (hzC : ∀ i, z ≠ c i ∧ z ≠ d i ∧ ¬ G.Adj z (c i) ∧ ¬ G.Adj z (d i))
    (hsep : ∀ w ∈ T, w ≠ z ∧ ∀ i, w ≠ c i ∧ w ≠ d i) : False := by
  sorry

end R36Paper.Prove2Me
