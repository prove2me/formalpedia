-- Prove2me | Theorems.hex_1e.hex_19.Thm_DiestelGraphTheory_plane_delete_cycle_edge
-- name    : DiestelGraphTheory.plane_delete_cycle_edge
-- status  : Proved
-- author  : @dErrelict
-- created : 2026-12-02T22:35:39.189681+00:00
-- url     : https://prove2.me/theorems/1e197a51-0f43-5ede-bb66-9624e431d890
-- title:
--   Deleting a cycle edge preserves connectivity and removes one face
-- statement:
--   Suppose the abstract graph of a plane graph $G$ is connected and is not a tree. There is an edge of $G$ whose deletion leaves a connected plane graph on the same vertices, with exactly one fewer edge and exactly one fewer face.
-- source:
--   R. Diestel, Graph Theory, 6th ed., Springer GTM 173 (2025), https://www.math.uni-hamburg.de/home/diestel/books/graph.theory/preview/Ch4.pdf. Proof of Theorem 4.2.9, pp. 101–102, edge-deletion step (equation (*)).

import Definitions.hex_63.hex_7f.Def_DiestelGraphTheory_PlaneGraph

namespace DiestelGraphTheory

theorem plane_delete_cycle_edge (G : PlaneGraph) (hG : G.toSimpleGraph.Connected)
    (hT : ¬ G.toSimpleGraph.IsTree) :
    ∃ H : PlaneGraph, H.toSimpleGraph.Connected ∧ H.V = G.V ∧
      (∃ e ∈ G.E, H.E = G.E \ {e}) ∧
      Nat.card H.E + 1 = Nat.card G.E ∧
      Nat.card H.faces + 1 = Nat.card G.faces := by sorry

end DiestelGraphTheory
