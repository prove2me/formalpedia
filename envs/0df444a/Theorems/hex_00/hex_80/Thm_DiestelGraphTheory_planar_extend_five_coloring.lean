-- Prove2me | Theorems.hex_00.hex_80.Thm_DiestelGraphTheory_planar_extend_five_coloring
-- name    : DiestelGraphTheory.planar_extend_five_coloring
-- status  : Proved
-- author  : @dErrelict
-- created : 2026-12-02T23:11:34.567889+00:00
-- url     : https://prove2.me/theorems/00802ea0-3c6b-5491-a160-db7583ea4cd1
-- title:
--   Five-colour extension at a vertex of degree at most five
-- statement:
--   Let a finite planar graph have a vertex of degree at most five. If deleting that vertex leaves a graph that can be coloured with five colours, then the original graph can also be coloured with five colours.
-- source:
--   R. Diestel, Graph Theory, 6th ed. (2025), https://www.math.uni-hamburg.de/home/diestel/books/graph.theory/preview/Ch4.pdf. Proposition 5.1.2, p. 124, the extension and Kempe-chain recolouring step.

import Definitions.hex_63.hex_7f.Def_DiestelGraphTheory_PlaneGraph

namespace DiestelGraphTheory

theorem planar_extend_five_coloring {V : Type*} [Finite V] (G : SimpleGraph V)
    (hG : IsPlanar G) (v : V) (hv : Nat.card (G.neighborSet v) ≤ 5)
    (hColor : (G.induce ({v}ᶜ : Set V)).Colorable 5) : G.Colorable 5 := by sorry

end DiestelGraphTheory
