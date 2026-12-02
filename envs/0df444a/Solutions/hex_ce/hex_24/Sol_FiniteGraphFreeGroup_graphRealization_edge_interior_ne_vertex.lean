-- Prove2me | solution 1 for FiniteGraphFreeGroup.graphRealization_edge_interior_ne_vertex
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T14:02:03.147251+00:00
-- url     : https://prove2.me/submissions/f15508b3-cdf3-40b5-bcd3-ee435a18d622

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
theorem _root_.solution {V : Type u} [Quiver.{u} V]
    (e : Quiver.Total V) {t : I} (ht0 : t ≠ 0) (ht1 : t ≠ 1) (v : V) :
    graphRealizationQuotient (Sum.inr ⟨graphDiscreteEdge e, t⟩) ≠ graphVertex v := by
  intro h
  have hlabel := congrArg graphRealizationEndpointLabelQuotient h
  simp [graphRealizationEndpointLabelQuotient_mk,
    graphRealizationEndpointLabel, ht0, ht1] at hlabel
end FiniteGraphFreeGroup
