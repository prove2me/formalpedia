-- Prove2me | Theorems.hex_13.hex_14.Thm_NRR_FoxNeuwirthOrderComplex_RouteBFiniteAvoidance_exists_mem_ball_avoiding_finset_of_null
-- name    : NRR.FoxNeuwirthOrderComplex.RouteBFiniteAvoidance.exists_mem_ball_avoiding_finset_of_null
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T02:04:31.61909+00:00
-- url     : https://prove2.me/theorems/13144adc-c3d9-4b39-ba18-9a1a32da6779
-- title:
--   Route BFinite Avoidance: exists mem ball avoiding finset of null
-- statement:
--   Ball form of `exists_mem_avoiding_finset_of_null`.
--
--   No geometric assumptions are hidden here: positivity of the ball measure is an
--   explicit hypothesis.  A later finite-dimensional specialization will discharge
--   it using positivity of Lebesgue measure on nonempty metric balls.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/RouteBFiniteAvoidance.lean#L88-L98
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/RouteBFiniteAvoidance.lean#L88-L98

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

theorem NRR.FoxNeuwirthOrderComplex.RouteBFiniteAvoidance.exists_mem_ball_avoiding_finset_of_null
    (μ : Measure E)
    (bad : ι → Set E)
    (indices : Finset ι)
    (center : E)
    (radius : ℝ)
    (hball : μ (Metric.ball center radius) ≠ 0)
    (hnull : ∀ i ∈ indices, μ (bad i) = 0) :
    ∃ x ∈ Metric.ball center radius, ∀ i ∈ indices, x ∉ bad i := by sorry
