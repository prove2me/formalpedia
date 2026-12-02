-- Prove2me | solution 1 for FiniteGraphFreeGroup.graphCoverRealizationProjection_vertexStar_preimage
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T14:08:25.219446+00:00
-- url     : https://prove2.me/submissions/535a386c-516f-4d68-88f5-a839c01e0fa5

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
import Theorems.hex_7e.hex_9f.Thm_FiniteGraphFreeGroup_graphVertexStarPre_saturated
import Theorems.hex_ae.hex_2b.Thm_FiniteGraphFreeGroup_graphRealizationMap_quotient
import Theorems.hex_f3.hex_c9.Thm_FiniteGraphFreeGroup_graphCoverRootVertex_projection
import Theorems.hex_3f.hex_ed.Thm_FiniteGraphFreeGroup_graphCoverPreMap_vertexStar_preimage
import Theorems.hex_86.hex_c9.Thm_FiniteGraphFreeGroup_graphCoverVertexStarPre_union_saturated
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

set_option autoImplicit true
open Set Function
open CategoryTheory CategoryTheory.SingleObj Quiver
open unitInterval
noncomputable section
universe u
open FiniteGraphFreeGroup
namespace FiniteGraphFreeGroup
theorem _root_.solution
    {V : Type u} [Quiver.{u} V] {root v : V} :
    graphCoverRealizationProjection root ⁻¹' graphVertexStar v =
      ⋃ x : graphCoverVertexOver root v, graphVertexStar x.1 := by
  ext z
  refine Quotient.inductionOn z ?_
  intro z
  constructor
  · intro hz
    change graphRealizationMap (graphCoverProjection root)
        (graphRealizationQuotient z) ∈ graphVertexStar v at hz
    rw [graphRealizationMap_quotient] at hz
    have hz' : graphRealizationQuotient
        (graphRealizationPreMap (graphCoverProjection root) z) ∈
        graphVertexStar v := hz
    rcases hz' with ⟨y, hy, hzy⟩
    have hrel := Quotient.exact hzy
    have hpre : graphRealizationPreMap (graphCoverProjection root) z ∈
        graphVertexStarPre v := (graphVertexStarPre_saturated v hrel).mp hy
    have hzunion : z ∈
        ⋃ x : graphCoverVertexOver root v, graphVertexStarPre x.1 := by
      rw [← graphCoverPreMap_vertexStar_preimage]
      exact hpre
    rcases Set.mem_iUnion.mp hzunion with ⟨x, hx⟩
    exact Set.mem_iUnion.mpr ⟨x, ⟨z, hx, rfl⟩⟩
  · intro hz
    rcases Set.mem_iUnion.mp hz with ⟨x, hx⟩
    rcases hx with ⟨y, hy, hzy⟩
    have hrel := Quotient.exact hzy
    have hyunion : y ∈
        ⋃ x : graphCoverVertexOver root v, graphVertexStarPre x.1 :=
      Set.mem_iUnion.mpr ⟨x, hy⟩
    have hzunion : z ∈
      ⋃ x : graphCoverVertexOver root v, graphVertexStarPre x.1 :=
      (graphCoverVertexStarPre_union_saturated hrel).mp hyunion
    have hpre : graphRealizationPreMap (graphCoverProjection root) z ∈
        graphVertexStarPre v := by
      have heq := (graphCoverPreMap_vertexStar_preimage (root := root) (v := v))
      change z ∈ graphRealizationPreMap (graphCoverProjection root) ⁻¹'
        graphVertexStarPre v
      rw [heq]
      exact hzunion
    change graphRealizationMap (graphCoverProjection root)
        (graphRealizationQuotient z) ∈ graphVertexStar v
    rw [graphRealizationMap_quotient]
    exact ⟨graphRealizationPreMap (graphCoverProjection root) z, hpre, rfl⟩
end FiniteGraphFreeGroup
