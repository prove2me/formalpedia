-- Prove2me | solution 1 for GrothendieckBessel.probability_measures_compact
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T10:50:41.965854+00:00
-- url     : https://prove2.me/submissions/71150772-273c-446e-ae3a-5143489274e5

import Definitions.hex_35.hex_60.Def_Lean_Code_FiniteBlackBox
import Mathlib.Analysis.InnerProductSpace.EuclideanDist
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Measure.FiniteMeasurePi
import Mathlib.MeasureTheory.Measure.Prokhorov
import Definitions.hex_65.hex_af.Def_Lean_Code_ProbabilityMoments

set_option autoImplicit true
noncomputable section
open MeasureTheory Set Filter Topology
open scoped BigOperators ComplexConjugate ENNReal BoundedContinuousFunction
open GrothendieckBessel
namespace GrothendieckBessel
theorem _root_.solution
    (X : Type*) [TopologicalSpace X] [CompactSpace X] [MeasurableSpace X]
    [T2Space X] [BorelSpace X] :
    CompactSpace (ProbabilityMeasure X) := by
  infer_instance
end GrothendieckBessel
