-- Prove2me | solution 1 for CVQKD.Parallel.Reconciliation.FiniteClassicalKernel.mapDensity_indicator_eq
-- status  : ACCEPTED   (prove)
-- author  : @Anthony Leverrier
-- created : 2026-12-19T08:30:59.318796+00:00
-- url     : https://prove2.me/submissions/d58529d0-aeb9-4a77-a15d-f35861be8c18

import Definitions.hex_5e.hex_a3.Def_CVQKD_Parallel_Reconciliation_PrehashIntegral
import Definitions.hex_4b.hex_d3.Def_CVQKD_Parallel_Reconciliation_PrehashKernel
import Definitions.hex_e3.hex_33.Def_CVQKD_TraceClass_Hermitian
import Definitions.hex_12.hex_93.Def_CVQKD_TraceClass_PositiveIntegral

noncomputable section

/-! Finite classical outputs are finite-indexed families of the existing
`HermitianTC E`. A kernel acts on the full retained continuous record, and the
same explicit positive integral is used for a real state and its witness. -/
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators ComplexOrder
open MeasureTheory Filter TopologicalSpace
open CVQKD
open CVQKD.Parallel
open CVQKD.Parallel.Reconciliation
open CVQKD.TraceClass CVQKD.TraceClass.HermitianTC ContinuousLinearMap
variable {X I E : Type*} [MeasurableSpace X] [Fintype I]
  {μ : Measure X}
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E] [SeparableSpace E]
open CVQKD.Parallel.Reconciliation.FiniteClassicalKernel
set_option linter.unusedSectionVars false

theorem solution (K : FiniteClassicalKernel X I)
    (A : Set X) (hK : ∀ i x, x ∉ A → K.weight i x = 0)
    (f : X → HermitianTC E) : K.mapDensity (A.indicator f) μ = K.mapDensity f μ := by
  classical
  funext i
  unfold mapDensity
  congr 1
  funext x
  by_cases hx : x ∈ A
  · simp [selectedDensity, hx]
  · simp [selectedDensity, hx, hK i x hx]
