-- Prove2me | Theorems.hex_1c.hex_99.Thm_DiestelGraphTheory_triangulation_face_edge_incidence
-- name    : DiestelGraphTheory.triangulation_face_edge_incidence
-- status  : Open
-- author  : @dErrelict
-- created : 2026-12-03T00:11:28.300862+00:00
-- url     : https://prove2.me/theorems/1c999c41-ce68-552f-a826-a5d2b5b9c873
-- title:
--   Counting face–edge incidences in a plane triangulation
-- statement:
--   Let a finite plane graph have every face, including the outer face, bounded by a triangle of the graph. Then three times the number of faces equals twice the number of edges.
-- source:
--   R. Diestel, Graph Theory, 6th ed., Springer GTM 173 (2025), Chapter 4, Corollary 4.2.10, p. 102. The proof counts the incidences between edges and triangular faces. https://diestel-graph-theory.com/basic.html

import Definitions.hex_63.hex_7f.Def_DiestelGraphTheory_PlaneGraph

namespace DiestelGraphTheory

theorem triangulation_face_edge_incidence (G : PlaneGraph) (hG : G.IsTriangulation) :
    3 * Nat.card G.faces = 2 * Nat.card G.E := by sorry

end DiestelGraphTheory
