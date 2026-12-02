-- Prove2me | solution 1 for FiniteGraphFreeGroup.graphCoverCostarEquiv_map_eq_of_total_eq
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T14:06:26.676344+00:00
-- url     : https://prove2.me/submissions/34d481e4-77fa-4e8b-95e3-1a852fd1b672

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
    {V : Type u} [Quiver.{u} V] {root : V}
    (x : graphCoverVertex root)
    (e f : Quiver.Total (graphCoverVertex root))
    (he : e.right = x) (hf : f.right = x)
    (htot : (⟨e.left.1, e.right.1, e.hom.1⟩ : Quiver.Total V) =
      ⟨f.left.1, f.right.1, f.hom.1⟩) :
    (graphCoverCostarEquiv root x) ⟨e.left, he ▸ e.hom⟩ =
      (graphCoverCostarEquiv root x) ⟨f.left, hf ▸ f.hom⟩ := by
  change (graphCoverProjection root).costar x
      ⟨e.left, he ▸ e.hom⟩ =
    (graphCoverProjection root).costar x
      ⟨f.left, hf ▸ f.hom⟩
  apply Sigma.ext
  · exact (Quiver.Total.ext_iff.mp htot).1
  · change (he ▸ e.hom).1 ≍ (hf ▸ f.hom).1
    have hecast : (he ▸ e.hom).1 ≍ e.hom.1 := by
      cases he
      exact HEq.rfl
    have hfcast : (hf ▸ f.hom).1 ≍ f.hom.1 := by
      cases hf
      exact HEq.rfl
    have hh := (Quiver.Total.ext_iff.mp htot).2.2
    exact hecast.trans (hh.trans hfcast.symm)
end FiniteGraphFreeGroup
