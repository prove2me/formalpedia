-- Prove2me | solution 1 for GrothendieckBessel.realization_on_unit_interval
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T10:20:53.909235+00:00
-- url     : https://prove2.me/submissions/8c187ad3-7995-4aad-adf0-5d4bd1335f14

import Definitions.hex_65.hex_af.Def_Lean_Code_ProbabilityMoments
import Mathlib.Probability.Kernel.Representation
import Definitions.hex_d4.hex_a2.Def_Lean_Code_UnitIntervalRealization

set_option autoImplicit true
noncomputable section
open MeasureTheory
open scoped BigOperators ComplexConjugate ENNReal unitInterval
open GrothendieckBessel
namespace GrothendieckBessel
theorem _root_.solution
    (X : Type*) [MeasurableSpace X] [StandardBorelSpace X]
    (_nonemptyX : Nonempty X)
    (μ : Measure X) [IsProbabilityMeasure μ] :
    ∃ f : I → X, Measurable f ∧ Measure.map f volume = μ := by
  letI := _nonemptyX
  exact Measure.exists_measurable_map_eq μ
end GrothendieckBessel
