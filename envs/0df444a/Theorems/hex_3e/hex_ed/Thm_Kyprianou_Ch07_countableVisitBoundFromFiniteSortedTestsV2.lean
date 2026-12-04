-- Prove2me | Theorems.hex_3e.hex_ed.Thm_Kyprianou_Ch07_countableVisitBoundFromFiniteSortedTestsV2
-- name    : Kyprianou.Ch07.countableVisitBoundFromFiniteSortedTestsV2
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-03T15:57:53.509176+00:00
-- url     : https://prove2.me/theorems/3eedc25c-2c59-5e9d-a8a8-3a23d8504b51
-- title:
--   Countable visit bounds follow from finite sorted grids
-- statement:
--   A uniform probability bound for all finite, strictly ordered sets of observation times at or after a cutoff extends to the search over all entries of a countable time sequence. Exhaust the sequence by finite sets, sort the times, and use continuity from below.
-- source:
--   Kyprianou (2006), Theorem 7.5, printed p. 184: supporting Lean lemma.

import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Data.Finset.Sort
import Mathlib.Topology.Instances.NNReal.Lemmas
open MeasureTheory Set Filter
open scoped NNReal ENNReal
set_option autoImplicit false

theorem Kyprianou.Ch07.countableVisitBoundFromFiniteSortedTestsV2
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    (s : ℕ → NNReal) (H : NNReal → Set Ω)
    (T : NNReal) (c U : ENNReal)
    (hm : ∀ t, MeasurableSet (H t))
    (hgrid : ∀ (k : ℕ) (grid : Fin k → NNReal), StrictMono grid →
      (∀ i, T ≤ grid i) → c * P {w | ∃ i, w ∈ H (grid i)} ≤ U) :
    c * P {w | ∃ i : ℕ, T ≤ s i ∧ w ∈ H (s i)} ≤ U := by
  sorry
