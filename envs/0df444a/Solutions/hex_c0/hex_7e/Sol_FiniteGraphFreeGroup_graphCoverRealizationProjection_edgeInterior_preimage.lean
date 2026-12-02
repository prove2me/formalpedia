-- Prove2me | solution 1 for FiniteGraphFreeGroup.graphCoverRealizationProjection_edgeInterior_preimage
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T14:08:15.377035+00:00
-- url     : https://prove2.me/submissions/64d2aa98-1f18-4eba-bb10-473a0501e7d5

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
import Theorems.hex_22.hex_cf.Thm_FiniteGraphFreeGroup_graphEdgeInterior_preimage
import Theorems.hex_8c.hex_a6.Thm_FiniteGraphFreeGroup_graphEdgePath_mem_graphEdgeInterior
import Theorems.hex_ae.hex_2b.Thm_FiniteGraphFreeGroup_graphRealizationMap_quotient
import Theorems.hex_f3.hex_c9.Thm_FiniteGraphFreeGroup_graphCoverRootVertex_projection
import Theorems.hex_65.hex_cc.Thm_FiniteGraphFreeGroup_graphCoverPreMap_vertex
import Theorems.hex_72.hex_25.Thm_FiniteGraphFreeGroup_graphCoverPreMap_edge
import Theorems.hex_de.hex_73.Thm_FiniteGraphFreeGroup_graphRealizationMap_edgePath
import Theorems.hex_db.hex_1e.Thm_FiniteGraphFreeGroup_graphRealizationMap_vertex
attribute [local simp] FiniteGraphFreeGroup.graphRealizationMap_edgePath
attribute [local simp] FiniteGraphFreeGroup.graphRealizationMap_vertex


attribute [local simp] FiniteGraphFreeGroup.graphHalf_coe
attribute [local simp] FiniteGraphFreeGroup.graphHalf_pos
attribute [local simp] FiniteGraphFreeGroup.graphHalf_lt_one
attribute [local simp] FiniteGraphFreeGroup.graphHalf_not_lt_zero
attribute [local simp] FiniteGraphFreeGroup.one_not_lt_graphHalf
attribute [local simp] FiniteGraphFreeGroup.graphRealizationMap_quotient
attribute [local simp] FiniteGraphFreeGroup.graphCoverRootVertex_projection
attribute [local simp] FiniteGraphFreeGroup.graphCoverPreMap_vertex
attribute [local simp] FiniteGraphFreeGroup.graphCoverPreMap_edge

set_option autoImplicit true
open Set Function
open CategoryTheory CategoryTheory.SingleObj Quiver
open unitInterval
noncomputable section
universe u
open FiniteGraphFreeGroup
namespace FiniteGraphFreeGroup
theorem _root_.solution
    {V : Type u} [Quiver.{u} V] [WeaklyConnected V]
    {root : V} (e : Quiver.Total V) :
    graphCoverRealizationProjection root ⁻¹' graphEdgeInterior e =
      ⋃ d : graphCoverEdgeOver root e, graphEdgeInterior d.1 := by
  ext z
  refine Quotient.inductionOn z ?_
  intro z
  constructor
  · intro hz
    change graphRealizationMap (graphCoverProjection root)
        (graphRealizationQuotient z) ∈ graphEdgeInterior e at hz
    rw [graphRealizationMap_quotient] at hz
    have hpre : graphRealizationPreMap (graphCoverProjection root) z ∈
        graphEdgeInteriorPre e := by
      rw [← graphEdgeInterior_preimage]
      exact hz
    cases z with
    | inl zv =>
        have hfalse : False := by
          simpa [graphRealizationPreMap, graphCoverProjection,
            graphEdgeInteriorPre] using hpre
        exact hfalse.elim
    | inr z =>
        rcases z with ⟨ze, t⟩
        let d : Quiver.Total (graphCoverVertex root) := graphEdgeUnderlying ze
        have hpre' : graphCoverEdgeProjection root d = e ∧
            t ∈ Ioo (0 : I) 1 := by
          simpa [graphRealizationPreMap, graphCoverProjection,
            graphEdgeInteriorPre, graphEdgeUnderlying, graphDiscreteEdge,
            graphCoverEdgeProjection, d] using hpre
        refine Set.mem_iUnion.mpr ⟨⟨d, hpre'.1⟩, ?_⟩
        refine ⟨Sum.inr ⟨graphDiscreteEdge d, t⟩, ?_, ?_⟩
        · have hmem :
              graphDiscreteEdge (d : Quiver.Total (graphCoverVertex root)) =
                graphDiscreteEdge (d : Quiver.Total (graphCoverVertex root)) ∧
                  t ∈ Ioo (0 : I) 1 :=
            ⟨rfl, hpre'.2⟩
          simpa [graphEdgeInteriorPre] using hmem
        · rfl
  · intro hz
    rcases Set.mem_iUnion.mp hz with ⟨d, hd⟩
    rcases hd with ⟨w, hw, hwz⟩
    have hpw :
        graphCoverRealizationProjection root
            (graphRealizationQuotient w) ∈ graphEdgeInterior e := by
      cases w with
      | inl wv =>
          simp [graphEdgeInteriorPre] at hw
      | inr w =>
          rcases w with ⟨we, t⟩
          change we = graphDiscreteEdge d.1 ∧ t ∈ Ioo (0 : I) 1 at hw
          rcases hw with ⟨rfl, ht⟩
          have hmap :
              graphCoverRealizationProjection root
                  (graphEdgePath d.1 t) = graphEdgePath e t := by
            calc
              graphCoverRealizationProjection root (graphEdgePath d.1 t) =
                  graphEdgePath (graphCoverEdgeProjection root d.1) t := by
                exact graphRealizationMap_edgePath
                  (graphCoverProjection root) d.1 t
              _ = graphEdgePath e t := by rw [d.2]
          change graphCoverRealizationProjection root
              (graphEdgePath d.1 t) ∈ graphEdgeInterior e
          exact hmap.symm ▸ graphEdgePath_mem_graphEdgeInterior e ht.1 ht.2
    change graphCoverRealizationProjection root
        (graphRealizationQuotient z) ∈ graphEdgeInterior e
    exact (congrArg (graphCoverRealizationProjection root) hwz) ▸ hpw
end FiniteGraphFreeGroup
