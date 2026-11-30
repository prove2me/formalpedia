-- Prove2me | solution 1 for Kyprianou.Ch05.WorkerF.extendedExponentNonnegative
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-28T00:02:10.844865+00:00
-- url     : https://prove2.me/submissions/a167ded9-9137-4b7b-9831-f3e09eceadb1

import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Order.OrderClosed
import Mathlib.Topology.Algebra.Order.Field
open Filter Set
open scoped Topology
set_option autoImplicit false


/-- Nonnegative corrected tails imply nonnegativity of the constant term. -/
theorem solution
    (c : ℝ) (J : ℝ → ℝ) (hJ : Tendsto J atTop (nhds 0))
    (hpos : ∀ᶠ u in atTop, 0 ≤ c+J u) : 0 ≤ c := by
  have hl : Tendsto (fun u => c+J u) atTop (nhds c) := by
    have hc : Tendsto (fun _ : ℝ => c) atTop (nhds c) := tendsto_const_nhds
    have h := hc.add hJ
    simpa only [add_zero] using h
  exact ge_of_tendsto hl hpos
