-- Prove2me | solution 1 for FiniteGraphFreeGroup.graphVertexStarPre_isOpen
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T14:07:28.330657+00:00
-- url     : https://prove2.me/submissions/c4056aaa-4d40-4581-a30a-f82a9c3006f8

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
    (v : V) : IsOpen (graphVertexStarPre v) := by
  rw [isOpen_sum_iff]
  constructor
  · exact isOpen_discrete _
  · rw [isOpen_sigma_iff]
    intro e
    change IsOpen {t : I |
      ((graphEdgeUnderlying e).left = v ∧ t < graphHalf) ∨
        ((graphEdgeUnderlying e).right = v ∧ graphHalf < t)}
    by_cases hleft : (graphEdgeUnderlying e).left = v
    · by_cases hright : (graphEdgeUnderlying e).right = v
      · simp only [hleft, hright, true_and]
        change IsOpen {t : I | t < graphHalf ∨ graphHalf < t}
        exact isOpen_Iio.union isOpen_Ioi
      · simp only [hleft, hright, true_and, false_and, or_false]
        change IsOpen {t : I | t < graphHalf}
        exact isOpen_Iio
    · by_cases hright : (graphEdgeUnderlying e).right = v
      · simp only [hleft, hright, false_and, true_and, false_or]
        change IsOpen {t : I | graphHalf < t}
        exact isOpen_Ioi
      · simp only [hleft, hright, false_and, false_or]
        exact isOpen_empty
end FiniteGraphFreeGroup
