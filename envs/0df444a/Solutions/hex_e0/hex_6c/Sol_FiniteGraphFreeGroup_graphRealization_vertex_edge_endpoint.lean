-- Prove2me | solution 1 for FiniteGraphFreeGroup.graphRealization_vertex_edge_endpoint
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T14:06:42.349385+00:00
-- url     : https://prove2.me/submissions/0e4923a1-a788-4773-9b1d-bc42eaaf9f99

import Mathlib.Topology.Covering.Basic
import Mathlib.Topology.Homotopy.Lifting
import Definitions.hex_52.hex_e2.Def_FiniteGraphFreeGroup_Cover
import Definitions.hex_2e.hex_e2.Def_FiniteGraphFreeGroup_Realization
import Definitions.hex_19.hex_b8.Def_FiniteGraphFreeGroup_TopologicalCover
import Theorems.hex_93.hex_0c.Thm_FiniteGraphFreeGroup_graphHalf_coe
import Theorems.hex_7e.hex_b6.Thm_FiniteGraphFreeGroup_graphHalf_pos
import Theorems.hex_e7.hex_fb.Thm_FiniteGraphFreeGroup_graphHalf_lt_one
import Theorems.hex_d1.hex_e4.Thm_FiniteGraphFreeGroup_graphHalf_not_lt_zero
import Theorems.hex_99.hex_50.Thm_FiniteGraphFreeGroup_one_not_lt_graphHalf
import Theorems.hex_de.hex_73.Thm_FiniteGraphFreeGroup_graphRealizationMap_edgePath
import Theorems.hex_db.hex_1e.Thm_FiniteGraphFreeGroup_graphRealizationMap_vertex
attribute [local simp] FiniteGraphFreeGroup.graphRealizationMap_edgePath
attribute [local simp] FiniteGraphFreeGroup.graphRealizationMap_vertex


attribute [local simp] FiniteGraphFreeGroup.graphHalf_coe
attribute [local simp] FiniteGraphFreeGroup.graphHalf_pos
attribute [local simp] FiniteGraphFreeGroup.graphHalf_lt_one
attribute [local simp] FiniteGraphFreeGroup.graphHalf_not_lt_zero
attribute [local simp] FiniteGraphFreeGroup.one_not_lt_graphHalf

set_option autoImplicit true
open Set Function
open CategoryTheory CategoryTheory.SingleObj Quiver
open unitInterval
noncomputable section
universe u
open FiniteGraphFreeGroup
namespace FiniteGraphFreeGroup
theorem _root_.solution {V : Type u} [Quiver.{u} V]
    {v : V} {e : Quiver.Total V} {t : I}
    (h : graphRealizationQuotient (Sum.inl (graphDiscreteVertex v)) =
      graphRealizationQuotient (Sum.inr ⟨graphDiscreteEdge e, t⟩)) :
    t = 0 ∨ t = 1 := by
  by_cases ht0 : t = 0
  · exact Or.inl ht0
  by_cases ht1 : t = 1
  · exact Or.inr ht1
  have hl := congrArg graphRealizationEndpointLabelQuotient h
  simp [graphRealizationEndpointLabelQuotient_mk,
    graphRealizationEndpointLabel, ht0, ht1] at hl
end FiniteGraphFreeGroup
