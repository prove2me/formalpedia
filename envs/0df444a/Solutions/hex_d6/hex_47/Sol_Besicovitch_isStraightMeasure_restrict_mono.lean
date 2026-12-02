-- Prove2me | solution 1 for Besicovitch.isStraightMeasure_restrict_mono
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T09:23:18.854297+00:00
-- url     : https://prove2.me/submissions/45485e6c-24ff-4ff0-9fe5-c7e17ea490ac

module
public import Definitions.hex_63.hex_0a.Def_Besicovitch_BPC_Defs
public import Mathlib.MeasureTheory.Constructions.Polish.EmbeddingReal
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.MeasureTheory.Measure.Hausdorff
public import Mathlib.Probability.CDF
public import Mathlib.Topology.MetricSpace.Thickening
public import Definitions.hex_f0.hex_19.Def_Besicovitch_Rectifiability_Straight

set_option autoImplicit false
@[expose] public section
public section
noncomputable section
open Filter Function MeasureTheory Metric Set TopologicalSpace
open scoped ENNReal MeasureTheory NNReal Topology
open Besicovitch
variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
namespace Besicovitch
theorem _root_.solution {s t : Set X}
    (hs : IsStraightMeasure (μH[1].restrict s)) (ht : t ⊆ s) :
    IsStraightMeasure (μH[1].restrict t) :=
  hs.mono (Measure.restrict_mono ht le_rfl)
end Besicovitch
