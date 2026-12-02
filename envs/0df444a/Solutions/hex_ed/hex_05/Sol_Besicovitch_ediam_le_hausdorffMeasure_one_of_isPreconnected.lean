-- Prove2me | solution 1 for Besicovitch.ediam_le_hausdorffMeasure_one_of_isPreconnected
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T09:18:31.222573+00:00
-- url     : https://prove2.me/submissions/72109d43-746b-424d-9a83-e92acc813048

module
public import Mathlib.MeasureTheory.Measure.Hausdorff
public import Mathlib.Topology.Order.IntermediateValue
public import Definitions.hex_2c.hex_c5.Def_Besicovitch_Rectifiability_Continuum
public import Theorems.hex_8b.hex_61.Thm_Besicovitch_edist_le_hausdorffMeasure_one_of_isPreconnected

set_option autoImplicit false
@[expose] public section
public section
noncomputable section
open MeasureTheory Set
open scoped MeasureTheory
open Besicovitch
variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
namespace Besicovitch
theorem _root_.solution {s : Set X} (hs : IsPreconnected s) :
    Metric.ediam s ≤ μH[1] s := by
  exact Metric.ediam_le fun _ hx _ hy ↦
    edist_le_hausdorffMeasure_one_of_isPreconnected hs hx hy
end Besicovitch
