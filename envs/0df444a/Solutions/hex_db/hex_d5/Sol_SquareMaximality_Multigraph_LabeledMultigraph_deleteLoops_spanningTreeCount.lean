-- Prove2me | solution 1 for SquareMaximality.Multigraph.LabeledMultigraph.deleteLoops_spanningTreeCount
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T09:03:22.113357+00:00
-- url     : https://prove2.me/submissions/fe1fe0bf-6e13-410e-a572-d79d85320e01

import Definitions.hex_a0.hex_7e.Def_SquareMaximality_Multigraph_Basic
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.SetTheory.Cardinal.Finite
import Definitions.hex_a2.hex_af.Def_SquareMaximality_Multigraph_Trees

set_option autoImplicit true
set_option autoImplicit false
open SquareMaximality SquareMaximality.Multigraph
open SquareMaximality.Multigraph.LabeledMultigraph
variable {V E : Type*} (G : LabeledMultigraph V E)
namespace SquareMaximality.Multigraph.LabeledMultigraph
theorem _root_.solution [Fintype V] [Finite E] :
    G.deleteLoops.spanningTreeCount = G.spanningTreeCount := by
  classical
  unfold spanningTreeCount
  exact Nat.card_congr G.spanningTreeDeleteLoopsEquiv
end SquareMaximality.Multigraph.LabeledMultigraph
