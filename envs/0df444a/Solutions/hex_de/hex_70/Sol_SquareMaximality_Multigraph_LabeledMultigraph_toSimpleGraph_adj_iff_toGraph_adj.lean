-- Prove2me | solution 1 for SquareMaximality.Multigraph.LabeledMultigraph.toSimpleGraph_adj_iff_toGraph_adj
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T09:00:01.032606+00:00
-- url     : https://prove2.me/submissions/088d2aae-43bb-4aa4-83f3-e2a9c60da1c2

import Mathlib.Combinatorics.Graph.Basic
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Definitions.hex_a0.hex_7e.Def_SquareMaximality_Multigraph_Basic

set_option autoImplicit true
set_option autoImplicit false
open SquareMaximality SquareMaximality.Multigraph
open SquareMaximality.Multigraph.LabeledMultigraph
variable {V E : Type*} (G : LabeledMultigraph V E)
variable {e : E} {u v : V}
namespace SquareMaximality.Multigraph.LabeledMultigraph
theorem _root_.solution (u v : V) :
    G.toSimpleGraph.Adj u v ↔ u ≠ v ∧ G.toGraph.Adj u v := by
  rfl
end SquareMaximality.Multigraph.LabeledMultigraph
