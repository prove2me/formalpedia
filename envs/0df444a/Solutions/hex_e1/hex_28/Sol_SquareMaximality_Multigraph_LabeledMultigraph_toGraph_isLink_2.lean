-- Prove2me | solution 2 for SquareMaximality.Multigraph.LabeledMultigraph.toGraph_isLink
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T10:47:24.146275+00:00
-- url     : https://prove2.me/submissions/01cbb271-7197-4d86-a2c4-c42f8cea8695

import Mathlib.Combinatorics.Graph.Basic
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Definitions.hex_a0.hex_7e.Def_SquareMaximality_Multigraph_Basic
set_option autoImplicit true
set_option autoImplicit false
open SquareMaximality SquareMaximality.Multigraph
open SquareMaximality.Multigraph.LabeledMultigraph
variable {V E : Type*} (G : LabeledMultigraph V E)
variable {e : E} {u v : V}
theorem solution (e : E) (u v : V) : G.toGraph.IsLink e u v ↔ G.IsLink e u v := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
