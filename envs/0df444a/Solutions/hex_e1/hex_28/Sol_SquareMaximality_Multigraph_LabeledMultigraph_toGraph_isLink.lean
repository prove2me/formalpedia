-- Prove2me | solution 1 for SquareMaximality.Multigraph.LabeledMultigraph.toGraph_isLink
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T08:58:52.576062+00:00
-- url     : https://prove2.me/submissions/e1043fd4-c4ec-49c2-bf7a-4bf963f56cd0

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
theorem _root_.solution (e : E) (u v : V) : G.toGraph.IsLink e u v ↔ G.IsLink e u v :=
  Iff.rfl
end SquareMaximality.Multigraph.LabeledMultigraph
