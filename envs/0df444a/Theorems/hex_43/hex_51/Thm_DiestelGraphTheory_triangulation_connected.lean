-- Prove2me | Theorems.hex_43.hex_51.Thm_DiestelGraphTheory_triangulation_connected
-- name    : DiestelGraphTheory.triangulation_connected
-- status  : Open
-- author  : @dErrelict
-- created : 2026-12-03T00:11:28.299127+00:00
-- url     : https://prove2.me/theorems/4351bc48-0362-50ac-bd51-cc54412c488c
-- title:
--   A plane triangulation is connected
-- statement:
--   Let a finite plane graph have every face, including the outer face, bounded by a triangle of the graph. Then its underlying simple graph is connected.
-- source:
--   R. Diestel, Graph Theory, 6th ed., Springer GTM 173 (2025), Chapter 4, Corollary 4.2.10, p. 102. Connectivity of plane triangulations is used in the counting argument. https://diestel-graph-theory.com/basic.html

import Definitions.hex_63.hex_7f.Def_DiestelGraphTheory_PlaneGraph

namespace DiestelGraphTheory

theorem triangulation_connected (G : PlaneGraph) (hG : G.IsTriangulation) :
    G.toSimpleGraph.Connected := by sorry

end DiestelGraphTheory
