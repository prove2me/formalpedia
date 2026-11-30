-- Prove2me | Theorems.hex_32.hex_1b.Thm_subset_closure_dense_inter
-- name    : subset_closure_dense_inter
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-28T04:58:46.961757+00:00
-- url     : https://prove2.me/theorems/321b250a-f1e7-569e-bb08-b2fc46b40aed
-- title:
--   subset closure dense inter
-- statement:
--   The source theorem `subset_closure_dense_inter` is retained with its original mathematical proposition and hypotheses. Its formal statement is supplied from the certified source extraction.
-- source:
--   https://github.com/RemyDegenne/brownian-motion/blob/8fd8dc52830cdd07cf9cc8eadd533e284425fa6f/BrownianMotion/Gaussian/StochasticProcesses.lean#L30-L37

import Mathlib.MeasureTheory.Measure.MeasureSpaceDef



open MeasureTheory

variable {T Ω E : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {X Y : T → Ω → E}

open scoped Topology in
theorem subset_closure_dense_inter {α : Type*} [TopologicalSpace α] {T' U : Set α}
    (hT'_dense : Dense T') (hU : IsOpen U) :
    U ⊆ closure (T' ∩ U) := by sorry
