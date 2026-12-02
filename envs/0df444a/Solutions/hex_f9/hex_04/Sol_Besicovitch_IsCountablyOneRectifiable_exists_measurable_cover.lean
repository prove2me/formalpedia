-- Prove2me | solution 1 for Besicovitch.IsCountablyOneRectifiable.exists_measurable_cover
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T09:19:34.398722+00:00
-- url     : https://prove2.me/submissions/a59321d1-a1fa-4ccf-a80b-ab8045fbc072

module
public import Definitions.hex_dc.hex_8a.Def_Besicovitch_Rectifiability_Basic
public import Mathlib.Topology.Compactness.SigmaCompact
public import Mathlib.Topology.Order.IsLUB
public import Definitions.hex_c9.hex_cf.Def_Besicovitch_Rectifiability_Decomposition
public import Theorems.hex_78.hex_99.Thm_Besicovitch_measurableSet_iUnion_range_of_lipschitz
public import Theorems.hex_d1.hex_76.Thm_Besicovitch_isCountablyOneRectifiable_empty
attribute [local simp] Besicovitch.isCountablyOneRectifiable_empty



set_option autoImplicit false
@[expose] public section
public section
noncomputable section
open Filter MeasureTheory Set
open scoped ENNReal MeasureTheory NNReal Topology
open Besicovitch
variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
namespace Besicovitch
namespace IsCountablyOneRectifiable
theorem _root_.solution {s : Set X}
    (hs : IsCountablyOneRectifiable s) :
    ∃ t : Set X, MeasurableSet t ∧ IsCountablyOneRectifiable t ∧ μH[1] (s \ t) = 0 := by
  obtain ⟨f, hf, hnull⟩ := hs
  refine ⟨⋃ i, range (f i), measurableSet_iUnion_range_of_lipschitz hf, ?_, hnull⟩
  exact ⟨f, hf, by simp⟩
end IsCountablyOneRectifiable
end Besicovitch
