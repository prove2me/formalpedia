-- Prove2me | solution 1 for FiniteGraphFreeGroup.graphFundamentalGroupEquiv_nonempty
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T14:02:35.835674+00:00
-- url     : https://prove2.me/submissions/989db3af-3755-4666-8472-18ceb3a9742e

import Mathlib.GroupTheory.FreeAbelianGroup
import Mathlib.GroupTheory.FreeGroup.Reduce
import Definitions.hex_df.hex_c0.Def_FiniteGraphFreeGroup_Proof
import Definitions.hex_6e.hex_4d.Def_FiniteGraphFreeGroup_Consequences

set_option autoImplicit true
open Set Function
open CategoryTheory CategoryTheory.SingleObj Quiver FreeGroup
noncomputable section
universe u
open FiniteGraphFreeGroup
namespace FiniteGraphFreeGroup
theorem _root_.solution {V : Type u} [Quiver.{u} V]
    [Fintype V] [FiniteQuiver V] [WeaklyConnected V] (root : V) :
    Nonempty (graphFundamentalGroup root ≃* FreeGroup (Fin (cycleRank (V := V)))) :=
  ⟨graphFundamentalGroupEquiv root⟩
end FiniteGraphFreeGroup
