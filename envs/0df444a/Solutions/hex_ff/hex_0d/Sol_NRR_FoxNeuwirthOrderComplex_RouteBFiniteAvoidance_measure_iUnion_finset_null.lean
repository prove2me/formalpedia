-- Prove2me | solution 1 for NRR.FoxNeuwirthOrderComplex.RouteBFiniteAvoidance.measure_iUnion_finset_null
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T02:04:21.785137+00:00
-- url     : https://prove2.me/submissions/d6233fbc-8721-4309-ae43-61931e16fee4

import Mathlib.MeasureTheory.Measure.Typeclasses.Finite
import Mathlib.Topology.MetricSpace.Pseudo.Defs
import Definitions.hex_fb.hex_be.Def_NRR_PrimePolyhedron_FoxNeuwirth_RouteBFiniteAvoidance

set_option autoImplicit true
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySimpa false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unusedSectionVars false
open NRR
open NRR.FoxNeuwirthOrderComplex
open NRR.FoxNeuwirthOrderComplex.RouteBFiniteAvoidance
open MeasureTheory
variable {E ι : Type*} [PseudoMetricSpace E] [MeasurableSpace E]
namespace NRR.FoxNeuwirthOrderComplex.RouteBFiniteAvoidance
theorem _root_.solution
    (μ : Measure E)
    (bad : ι → Set E)
    (indices : Finset ι)
    (hnull : ∀ i ∈ indices, μ (bad i) = 0) :
    μ (⋃ i : {i // i ∈ indices}, bad i.1) = 0 := by
  apply measure_iUnion_null
  intro i
  exact hnull i.1 i.2
end NRR.FoxNeuwirthOrderComplex.RouteBFiniteAvoidance
