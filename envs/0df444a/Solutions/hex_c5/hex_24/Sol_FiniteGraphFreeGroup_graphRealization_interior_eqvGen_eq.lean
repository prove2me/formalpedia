-- Prove2me | solution 1 for FiniteGraphFreeGroup.graphRealization_interior_eqvGen_eq
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T14:08:36.680572+00:00
-- url     : https://prove2.me/submissions/1996d5aa-7dbb-41b8-8fcc-2519c064db80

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
import Theorems.hex_56.hex_4e.Thm_FiniteGraphFreeGroup_graphRealization_eqvGen_interiorLabel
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
theorem _root_.solution {V : Type u}
    [Quiver.{u} V] {e e' : Quiver.Total V} {t t' : I}
    (ht0 : 0 < t) (ht1 : t < 1) (ht0' : 0 < t') (ht1' : t' < 1)
    (h : Relation.EqvGen (graphRealizationGenerator (V := V))
      (Sum.inr ⟨graphDiscreteEdge e, t⟩)
      (Sum.inr ⟨graphDiscreteEdge e', t'⟩)) :
    e = e' ∧ t = t' := by
  have hl := graphRealization_eqvGen_interiorLabel h
  have hne0 : t ≠ 0 := ne_of_gt ht0
  have hne1 : t ≠ 1 := ne_of_lt ht1
  have hne0' : t' ≠ 0 := ne_of_gt ht0'
  have hne1' : t' ≠ 1 := ne_of_lt ht1'
  simp only [graphRealizationInteriorLabel, hne0, hne1, hne0', hne1',
    false_or, ↓reduceIte, Option.some.injEq] at hl
  exact Prod.ext_iff.mp hl
end FiniteGraphFreeGroup
