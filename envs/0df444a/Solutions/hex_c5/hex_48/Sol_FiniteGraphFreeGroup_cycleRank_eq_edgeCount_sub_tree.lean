-- Prove2me | solution 1 for FiniteGraphFreeGroup.cycleRank_eq_edgeCount_sub_tree
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T14:03:48.207926+00:00
-- url     : https://prove2.me/submissions/351a224e-4205-4d42-b598-78f5111c3d76

import Mathlib.GroupTheory.FreeAbelianGroup
import Mathlib.GroupTheory.FreeGroup.Reduce
import Definitions.hex_df.hex_c0.Def_FiniteGraphFreeGroup_Proof
import Definitions.hex_6e.hex_4d.Def_FiniteGraphFreeGroup_Consequences
import Theorems.hex_26.hex_70.Thm_FiniteGraphFreeGroup_graph_tree_edge_count_le

set_option autoImplicit true
open Set Function
open CategoryTheory CategoryTheory.SingleObj Quiver FreeGroup
noncomputable section
universe u
open FiniteGraphFreeGroup
namespace FiniteGraphFreeGroup
theorem _root_.solution {V : Type u} [Quiver.{u} V]
    [Fintype V] [FiniteQuiver V] [WeaklyConnected V] (root : V) :
    cycleRank (V := V) = edgeCount (V := V) - (vertexCount (V := V) - 1) := by
  have htree := graph_tree_edge_count_le root
  have hVpos : 1 ≤ vertexCount (V := V) := Fintype.card_pos_iff.mpr ⟨root⟩
  change edgeCount (V := V) + 1 - vertexCount (V := V) =
    edgeCount (V := V) - (vertexCount (V := V) - 1)
  omega
end FiniteGraphFreeGroup
