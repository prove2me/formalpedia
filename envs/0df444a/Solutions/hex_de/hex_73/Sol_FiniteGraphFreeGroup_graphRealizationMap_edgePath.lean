-- Prove2me | solution 1 for FiniteGraphFreeGroup.graphRealizationMap_edgePath
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T14:01:43.778136+00:00
-- url     : https://prove2.me/submissions/dbfb88e8-1ab5-4d08-acf7-8154621441cf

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
    [Quiver.{u} W] (F : V ⥤q W) (e : Quiver.Total V) (t : I) :
    graphRealizationMap F (graphEdgePath e t) =
      graphEdgePath ⟨F.obj e.left, F.obj e.right, F.map e.hom⟩ t := by
  rfl
end FiniteGraphFreeGroup
