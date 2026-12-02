-- Prove2me | solution 1 for FiniteGraphFreeGroup.graphRealizationMap_vertex
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T14:01:43.286118+00:00
-- url     : https://prove2.me/submissions/e4fdb58a-b2ea-4b13-a0fd-00c94e480f28

import Mathlib.AlgebraicTopology.FundamentalGroupoid.FundamentalGroup
import Mathlib.AlgebraicTopology.FundamentalGroupoid.InducedMaps
import Mathlib.Topology.Connected.PathConnected
import Mathlib.Topology.Constructions
import Mathlib.Topology.Order
import Definitions.hex_df.hex_c0.Def_FiniteGraphFreeGroup_Proof
import Definitions.hex_2e.hex_e2.Def_FiniteGraphFreeGroup_Realization

set_option autoImplicit true
open Set Function
open CategoryTheory CategoryTheory.SingleObj Quiver
open unitInterval
noncomputable section
universe u
open FiniteGraphFreeGroup
namespace FiniteGraphFreeGroup
theorem _root_.solution {V W : Type u} [Quiver.{u} V]
    [Quiver.{u} W] (F : V ⥤q W) (v : V) :
    graphRealizationMap F (graphVertex v) = graphVertex (F.obj v) := by
  rfl
end FiniteGraphFreeGroup
