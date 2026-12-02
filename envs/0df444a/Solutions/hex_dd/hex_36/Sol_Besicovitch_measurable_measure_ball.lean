-- Prove2me | solution 1 for Besicovitch.measurable_measure_ball
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T09:17:36.345344+00:00
-- url     : https://prove2.me/submissions/cc4034c7-bf01-4bd7-afbe-a5df3550b5b0

module
public import Definitions.hex_14.hex_41.Def_Besicovitch_Measure_DensityBasic
public import Mathlib.MeasureTheory.Measure.Prod
public import Definitions.hex_70.hex_8f.Def_Besicovitch_Measure_UniformDensity

set_option autoImplicit false
@[expose] public section
public section
noncomputable section
open Filter MeasureTheory Set
open scoped ENNReal MeasureTheory Topology
open Besicovitch
variable {X : Type*} [MetricSpace X] [MeasurableSpace X]
namespace Besicovitch
theorem _root_.solution [SecondCountableTopology X] [OpensMeasurableSpace X]
    (mu : Measure X) [SFinite mu] (r : ℝ) :
    Measurable fun x ↦ mu (Metric.ball x r) := by
  let ballRelation : Set (X × X) :=
    {p | dist p.1 p.2 < r}
  have relation_measurable : MeasurableSet ballRelation := by
    exact measurableSet_lt measurable_dist measurable_const
  have h := measurable_measure_prodMk_left (ν := mu) relation_measurable
  convert h using 1
  funext x
  congr 1
  ext y
  simp only [ballRelation, mem_setOf_eq, mem_preimage, Metric.mem_ball]
  rw [dist_comm]
end Besicovitch
