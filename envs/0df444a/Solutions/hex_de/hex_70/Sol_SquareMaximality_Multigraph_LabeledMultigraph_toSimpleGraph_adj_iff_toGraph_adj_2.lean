-- Prove2me | solution 2 for SquareMaximality.Multigraph.LabeledMultigraph.toSimpleGraph_adj_iff_toGraph_adj
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T10:51:23.957973+00:00
-- url     : https://prove2.me/submissions/a2547bc0-ebee-4a87-8c79-0b79faadb441

import Mathlib.Combinatorics.Graph.Basic
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Definitions.hex_a0.hex_7e.Def_SquareMaximality_Multigraph_Basic
set_option autoImplicit true
set_option autoImplicit false
open SquareMaximality SquareMaximality.Multigraph
open SquareMaximality.Multigraph.LabeledMultigraph
variable {V E : Type*} (G : LabeledMultigraph V E)
variable {e : E} {u v : V}
theorem solution (u v : V) :
    G.toSimpleGraph.Adj u v ↔ u ≠ v ∧ G.toGraph.Adj u v := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
