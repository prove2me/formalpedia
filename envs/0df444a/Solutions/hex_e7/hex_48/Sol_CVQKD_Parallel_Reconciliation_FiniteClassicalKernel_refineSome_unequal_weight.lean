-- Prove2me | solution 1 for CVQKD.Parallel.Reconciliation.FiniteClassicalKernel.refineSome_unequal_weight
-- status  : ACCEPTED   (prove)
-- author  : @Anthony Leverrier
-- created : 2026-12-19T13:14:07.167676+00:00
-- url     : https://prove2.me/submissions/f3a6098f-9302-473c-85b3-29a5ef651406

import Definitions.hex_4b.hex_d3.Def_CVQKD_Parallel_Reconciliation_PrehashKernel
import Definitions.hex_bf.hex_77.Def_CVQKD_Parallel_Reconciliation_PrehashSeeded
import Definitions.hex_51.hex_f2.Def_CVQKD_Security_ClassicalRefinement

noncomputable section

/-! Retain an actual Option-valued decoded output in a finite classical kernel.
Existence on accepted support is proved by callers, not silently totalised. -/
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators Classical ComplexOrder
open MeasureTheory Filter TopologicalSpace
open CVQKD
open CVQKD.Parallel
open CVQKD.Parallel.Reconciliation
open CVQKD.Parallel.Reconciliation.FiniteClassicalKernel
open CVQKD.TraceClass CVQKD.TraceClass.HermitianTC
variable {X I A : Type*} [MeasurableSpace X] [Fintype I] [Fintype A] [DecidableEq A]
  [MeasurableSpace (Option A)] [MeasurableSingletonClass (Option A)]

theorem solution (K : FiniteClassicalKernel X I)
    (guess : I → X → Option A) (hg : ∀ i, Measurable (guess i))
    (hsupport : ∀ i x, guess i x = none → K.weight i x = 0)
    (target : I → A) (i : I) (x : X) :
    (∑ a, if a = target i then 0 else (K.refineSome guess hg).weight (a,i) x) =
      if guess i x = some (target i) then 0 else K.weight i x := by
  cases h : guess i x with
  | none => simp [refineSome, h, hsupport i x h]
  | some a =>
    rw [Finset.sum_eq_single a]
    · simp [refineSome, h]
    · intro b _ hba
      simp [refineSome, h, Ne.symm hba]
    · simp
