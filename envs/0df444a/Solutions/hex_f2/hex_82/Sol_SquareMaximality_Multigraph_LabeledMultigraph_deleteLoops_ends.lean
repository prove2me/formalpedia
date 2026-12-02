-- Prove2me | solution 1 for SquareMaximality.Multigraph.LabeledMultigraph.deleteLoops_ends
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T08:58:48.375833+00:00
-- url     : https://prove2.me/submissions/46de2586-35d5-4b41-9a34-e6b38257a002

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
theorem _root_.solution (e : G.NonLoopEdge) : G.deleteLoops.ends e = G.ends e.1 :=
  rfl
end SquareMaximality.Multigraph.LabeledMultigraph
